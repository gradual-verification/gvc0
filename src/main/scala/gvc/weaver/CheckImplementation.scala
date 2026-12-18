package gvc.weaver

import scala.collection.mutable
import gvc.transformer.IR
import gvc.transformer.IRPrinter

// Everything needed for runtime to find a field
case class FieldAccess(
  instanceId: IR.Expression, // objects runtime id
  fieldIndex: IR.Expression, // which field?
  numFields: IR.Expression,  // how many fields are there?
  expression: String         // debugging output
)

sealed trait CheckMode {
  def prefix: String
  def perms: IR.Expression
  def withPerms(perms: IR.Expression): CheckMode
  def guarded: Boolean

  def visitPerm(
    runtime: CheckRuntime,
    field: FieldAccess,
    permNum: IR.Expression,
    permDenom: IR.Expression
  ): Seq[IR.Op]

  def visitBool(
    runtime: CheckRuntime,
    value: IR.Expression
  ): Seq[IR.Op]
}

case class AssertMode(val perms: IR.Expression) extends CheckMode {
  def prefix = "assert_"
  def withPerms(perms: IR.Expression): CheckMode = AssertMode(perms)
  def guarded = true

  def visitPerm(
    runtime: CheckRuntime,
    field: FieldAccess,
    permNum: IR.Expression,
    permDenom: IR.Expression
  ): Seq[IR.Op] = {
    val error = new IR.StringLit(s"No permission to access '${field.expression}'")
    val args = List(perms, field.instanceId, field.fieldIndex, permNum, permDenom, error)
    val invoke = new IR.Invoke(runtime.assert, args, None)
    Seq(invoke)
  }

  def visitBool(runtime: CheckRuntime, value: IR.Expression): Seq[IR.Op] = {
    val assert = new IR.Assert(value, IR.AssertKind.Imperative)
    Seq(assert)
  }
}
case class AddMode(val perms: IR.Expression, val guarded: Boolean = true) extends CheckMode {
  def prefix = "add_"
  def withPerms(perms: IR.Expression): CheckMode = AddMode(perms)

  def visitPerm(
    runtime: CheckRuntime,
    field: FieldAccess,
    permNum: IR.Expression,
    permDenom: IR.Expression
  ): Seq[IR.Op] = {
    // TODO (?): We need to also add permissions required for framing
    val error = new IR.StringLit(s"Invalid aliasing - '${field.expression}' overlaps with existing permission")
    val args = List(perms, field.instanceId, field.numFields, field.fieldIndex, permNum, permDenom, error)
    val invoke = new IR.Invoke(runtime.add, args, None)
    Seq(invoke)
  }

  def visitBool(runtime: CheckRuntime, value: IR.Expression): Seq[IR.Op] =
    Seq.empty
}
case class RemoveMode(val perms: IR.Expression) extends CheckMode {
  def prefix = "remove_"
  def withPerms(perms: IR.Expression): CheckMode = RemoveMode(perms)
  def guarded = false

  def visitPerm(
    runtime: CheckRuntime,
    field: FieldAccess,
    permNum: IR.Expression,
    permDenom: IR.Expression
  ): Seq[IR.Op] = {
    val error = new IR.StringLit(s"No permission to access '${field.expression}'")
    val args = List(perms, field.instanceId, field.fieldIndex, permNum, permDenom, error)
    val invoke = new IR.Invoke(runtime.remove, args, None)
    Seq(invoke)
  }

  def visitBool(runtime: CheckRuntime, value: IR.Expression): Seq[IR.Op] =
    Seq.empty
}

object CheckImplementation {
  // turn IR permission amount into runtime amount
  def splitPermission(
    permission: Option[IR.Expression]
  ): Option[(IR.Expression, IR.Expression)] =
    permission.flatMap {
      case int: IR.IntLit if int.value == 1 => None
      case bin: IR.Binary if bin.operator == IR.BinaryOp.Divide =>
        Some((bin.left, bin.right))
      case p =>
        throw new WeaverException(s"Unsupported permission expression: ${IRPrinter.print(p)}")
    }
}

class CheckImplementation(
    program: IR.Program,
    val runtime: CheckRuntime,
    structIds: Map[String, IR.StructField]
) {
  private val predicateImplementations =
    mutable.Map[(String, String), Option[IR.MethodDefinition]]()

  private def resolvePredicateDefinition(
      modes: List[CheckMode],
      pred: IR.Predicate
  ): Option[IR.MethodDefinition] = {
    val prefix = modes.map(_.prefix).mkString

    predicateImplementations.getOrElse(
      (prefix, pred.name),
      implementPredicate(modes, pred)
    )
  }

  private def implementPredicate(
      modes: List[CheckMode],
      pred: IR.Predicate
  ): Option[IR.MethodDefinition] = {
    // TODO: allow name collisions when adding methods
    val prefix = modes.map(_.prefix.mkString).mkString
    val methodName = prefix + pred.name

    val defn = program.addMethod(methodName, None)
    predicateImplementations += ((prefix, pred.name) -> Some(defn))

    val predParams = pred.parameters
      .map((p: IR.Var) => p -> defn.addParameter(p.varType, p.name))
      .toMap

    val childModes = modes.map(mode => {
      val paramName = mode.prefix + "perms"
      val param = defn.addParameter(runtime.ownedFieldsRef, paramName)
      mode.withPerms(param)
    })

    val context = new PredicateContext(pred, predParams)
    val ops =
      translate(pred.expression, context, childModes)

    if (ops.nonEmpty) {
      defn.body ++= ops
      Some(defn)
    } else {
      // Otherwise, this predicate implementation is a no-op, and it can be ignored
      // TODO: Remove the no-op method definition
      predicateImplementations.update((prefix, pred.name), None)
      None
    }
  }

  def structIdField(struct: IR.StructDefinition): IR.StructField =
    structIds(struct.name)

  def translate(
    expr: IR.Expression,
    context: SpecificationContext,
    modes: List[CheckMode]
  ): Seq[IR.Op] = expr match {
    case acc: IR.Accessibility =>
      acc.member match {
        case member: IR.FieldMember =>
          val permission = CheckImplementation.splitPermission(acc.permission.map(context.convert))
          translateFieldPermission(member, modes, context, permission)
        case member =>
          throw new WeaverException(
            "Invalid member '" + IRPrinter.print(member) + "' in specification.")
      }
    case instance: IR.PredicateInstance =>
      translatePredicateInstance(instance, modes, context)

    case imp: IR.Imprecise =>
      imp.precise match {
        case None => Seq.empty
        case Some(precise) =>
          translate(precise, context, modes)
      }

    case conditional: IR.Conditional =>
      val trueOps = translate(conditional.ifTrue, context, modes)
      val falseOps = translate(conditional.ifFalse, context, modes)
      val condition = context.convert(conditional.condition)
      (trueOps.isEmpty, falseOps.isEmpty) match {
        case (false, false) =>
          val ifStmt = new IR.If(condition)
          ifStmt.ifTrue ++= trueOps
          ifStmt.ifFalse ++= falseOps
          Seq(ifStmt)

        case (false, true) =>
          val ifStmt = new IR.If(condition)
          ifStmt.ifTrue ++= trueOps
          Seq(ifStmt)

        case (true, false) =>
          val ifStmt =
            new IR.If(new IR.Unary(IR.UnaryOp.Not, condition))
          ifStmt.ifTrue ++= falseOps
          Seq(ifStmt)

        case (true, true) =>
          Seq.empty
      }

    case binary: IR.Binary if binary.operator == IR.BinaryOp.And =>
      Seq.concat(
        translate(binary.left, context, modes),
        translate(binary.right, context, modes)
      )

    case expr => {
      val converted = context.convert(expr)
      modes.flatMap(_.visitBool(runtime, converted))
    }
  }

  private def resolveFieldAccess(
    member: IR.FieldMember,
    guarded: Boolean,
    context: SpecificationContext
  ): FieldAccess = {
    val converted = context.convert(member)
    val root = converted.root
    val struct = converted.field.struct match {
      case s: IR.Struct =>
        s
      case s =>
        throw new WeaverException("Cannot access fields of struct " + s.name)
    }

    // Get the expression to access the instance ID
    val instanceId: IR.Expression =
      root.valueType match {
        case None =>
          // If valueType is not defined, there is a NULL dereference in
          // the expression, so we cannot compile it
          if (guarded)
            new IR.IntLit(-1)
          else
            throw new WeaverException("Invalid NULL dereference")
        case Some(_) => {
          val id = new IR.FieldMember(root, structIdField(struct))
          if (guarded) {
            // Convert to `root == null ? -1 : root->_id`
            val nullCheck = new IR.Binary(IR.BinaryOp.Equal, root, new IR.NullLit())
            new IR.Conditional(nullCheck, new IR.IntLit(-1), id)
          } else {
            id
          }
        }
      }

    val fieldName = converted.field.name
    val fieldType = converted.field.valueType
    // TODO: Can we just use regular `indexOf`?
    val fieldIndex = new IR.IntLit(struct.fields.indexWhere(
      f => f.name == fieldName && f.valueType == fieldType))
    val numFields = new IR.IntLit(struct.fields.length - 1)
    val expression = IRPrinter.print(converted)

    FieldAccess(instanceId, fieldIndex, numFields, expression)
  }

  //
  def translateFieldPermission(
    member: IR.FieldMember,
    modes: List[CheckMode],
    context: SpecificationContext,
    permission: Option[(IR.Expression, IR.Expression)] = None
  ): Seq[IR.Op] = {
    val field = resolveFieldAccess(member, modes.exists(_.guarded), context)
    val (permNum, permDenom) =
      permission.getOrElse((new IR.IntLit(1), new IR.IntLit(1)))
    OverflowGuard.check(permNum, permDenom) ++
      modes.flatMap(_.visitPerm(runtime, field, permNum, permDenom))
  }

  // read only checks
  def translateFieldAccessibility(
    member: IR.FieldMember,
    perms: IR.Expression,
    context: SpecificationContext
  ): Seq[IR.Op] = {
    val field = resolveFieldAccess(member, guarded = true, context)
    val error = new IR.StringLit(s"No permission to access '${field.expression}'")
    val args = List(perms, field.instanceId, field.fieldIndex, error)
    Seq(new IR.Invoke(runtime.assertAny, args, None))
  }

  def translatePredicateInstance(
    instance: IR.PredicateInstance,
    modes: List[CheckMode],
    context: SpecificationContext
  ): Seq[IR.Op] = {
    // Pass the predicate arguments followed by the permission sets
    val arguments =
      instance.arguments.map(context.convert) ::: modes.map(_.perms)

    resolvePredicateDefinition(modes, instance.predicate)
      .map(new IR.Invoke(_, arguments, None))
      .toSeq
  }

  def trackAllocation(alloc: IR.AllocStruct, perms: IR.Expression): Seq[IR.Op] = {
    val struct = alloc.struct match {
      case s: IR.Struct => s
      case _: IR.DependencyStruct =>
        throw new WeaverException("Cannot allocate library struct")
    }
    val idField = new IR.FieldMember(
      alloc.target,
      structIdField(struct)
    )

    new IR.Invoke(
      runtime.addStruct,
      List(perms, idField, new IR.IntLit(struct.fields.length-1)),
      None
    ) :: Nil
  }

  def permsType: IR.Type = runtime.ownedFieldsRef

  def init(target: IR.Expression): Seq[IR.Op] =
    Seq(new IR.Invoke(runtime.init, Nil, Some(target)))

  def join(target: IR.Expression, source: IR.Expression): Seq[IR.Op] = {
    val error = new IR.StringLit("Invalid permissions returned from method call")
    Seq(new IR.Invoke(runtime.join, List(target, source, error), None))
  }
}
