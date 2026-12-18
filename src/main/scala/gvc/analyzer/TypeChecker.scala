package gvc.analyzer
import scala.collection.mutable.HashMap
import gvc.analyzer.ComparisonOperation.EqualTo
import gvc.analyzer.ComparisonOperation.NotEqualTo
import gvc.analyzer.ComparisonOperation.LessThan
import gvc.analyzer.ComparisonOperation.GreaterThan
import gvc.analyzer.ComparisonOperation.GreaterThanOrEqualTo
import gvc.analyzer.ComparisonOperation.LessThanOrEqualTo
import viper.silver.utility.Common.Rational

object TypeChecker {
  def check(program: ResolvedProgram, errors: ErrorSink): Unit = {
    checkMethodDeclarations(program, errors)
    checkMethods(program, errors)
  }

  def checkMethodDeclarations(program: ResolvedProgram, errors: ErrorSink): Unit = {
    val initialDecls = HashMap[String, ResolvedMethodDeclaration]()

    for (decl <- program.methodDeclarations) {
      initialDecls.get(decl.name) match {
        case Some(initial) =>
          if (!initial.returnType.isEquivalent(decl.returnType) || !compatibleArguments(initial.arguments, decl.arguments))
            errors.error(decl, s"Mismatched types for method '${decl.name}'")
        case None =>
          initialDecls += (decl.name -> decl)
      }

      val invalidParams = decl.arguments.filterNot(arg => validDefinitionType(arg.valueType))
      for (arg <- invalidParams) {
        errors.error(arg, "Invalid parameter type: " + arg.valueType.name)
      }
    }
  }

  def checkMethods(program: ResolvedProgram, errors: ErrorSink): Unit = {
    for (method <- program.methodDefinitions) {
      method.declaration.precondition.foreach(checkExpression(errors, _))
      method.declaration.postcondition.foreach(checkExpression(errors, _))
      checkStatement(errors, method.declaration, method.body)
    }
  }

  def checkPredicateDeclarations(program: ResolvedProgram, errors: ErrorSink): Unit = {
    val initialDecls = HashMap[String, ResolvedPredicateDeclaration]()

    for (decl <- program.predicateDeclarations) {
      initialDecls.get(decl.name) match {
        case Some(initial) if !compatibleArguments(initial.arguments, decl.arguments) =>
            errors.error(decl, s"Mismatched types for predicate '${decl.name}'")
        case None => initialDecls += (decl.name -> decl)
        case _ => ()
      }

      val invalidParams = decl.arguments.filterNot(arg => validDefinitionType(arg.valueType))
      for (arg <- invalidParams) {
        errors.error(arg, "Invalid parameter type: " + arg.valueType.name)
      }
    }
  }

  def checkPredicates(program: ResolvedProgram, errors: ErrorSink): Unit = {
    for (pred <- program.predicateDefinitions) {
      checkExpression(errors, pred.body)
    }
  }

  def checkStatement(errors: ErrorSink,  method: ResolvedMethodDeclaration, statement: ResolvedStatement): Unit = {
    statement match {
      case expr: ResolvedExpressionStatement => {
        checkExpression(errors, expr.value)
        assertSmall(errors, expr.value)
      }

      case assign: ResolvedAssignment => {
        checkExpression(errors, assign.value)
        assertSmall(errors, assign.value)
        assertEquivalent(errors, assign.left, assign.value)
      }

      case incr: ResolvedIncrement => checkExpression(errors, incr.value)

      case iff: ResolvedIf => {
        checkExpression(errors, iff.condition)
        assertType(errors, iff.condition, BoolType)

        checkStatement(errors, method, iff.ifTrue)
        iff.ifFalse.map(checkStatement(errors, method, _))
      }

      case whil: ResolvedWhile => {
        checkExpression(errors, whil.condition)
        assertType(errors, whil.condition, BoolType)
        whil.invariant.foreach(checkExpression(errors, _))
        checkStatement(errors, method, whil.body)
      }

      case ret: ResolvedReturn => {
        ret.value match {
          case None => {
            if (method.returnType != VoidType) {
              errors.error(ret, "Must return a value from a non-void method")
            }
          }

          case Some(value) if method.returnType == VoidType => {
            errors.error(ret, "Cannot return a value from a void method")
          }

          case Some(value) => {
            checkExpression(errors, value)
            assertType(errors, value, method.returnType)
          }
        }
      }

      case assert: ResolvedAssert => {
        checkExpression(errors, assert.value)
        assertType(errors, assert.value, BoolType)
      }

      case assert: ResolvedAssertSpecification => {
        checkExpression(errors, assert.specification)
        assertType(errors, assert.specification, BoolType)
      }

      case fold: ResolvedFoldPredicate => checkExpression(errors, fold.predicate)
      case unfold: ResolvedUnfoldPredicate => checkExpression(errors, unfold.predicate)

      case error: ResolvedError => {
        checkExpression(errors, error.value)
        assertType(errors, error.value, StringType)
      }

      case block: ResolvedBlock => {
        val invalidVars = block.variableDefs.filterNot(v => validDefinitionType(v.valueType))
        for (variable <- invalidVars) {
          errors.error(variable, "Invalid variable type: " + variable.valueType.name)
        }

        for (stmt <- block.statements)
          checkStatement(errors, method, stmt)
      }
    }
  }

  def checkExpression(errors: ErrorSink, expression: ResolvedExpression): Unit = {
    expression match {
      case _: ResolvedVariableRef => ()

      case invoke: ResolvedInvoke => {
        for (arg <- invoke.arguments)
          checkExpression(errors, arg)
        
        invoke.method match {
          case None => ()
          case Some(method) => {
            if (method.arguments.length != invoke.arguments.length) {
              errors.error(invoke, s"Invalid number of arguments passed to '${invoke.methodName}'")
            } else {
              for ((defn, arg) <- method.arguments zip invoke.arguments) {
                assertType(errors, arg, defn.valueType)
              }
            }
          }
        }
      }

      case predicate: ResolvedPredicate => {
        for (arg <- predicate.arguments)
          checkExpression(errors, arg)
        
        predicate.predicate match {
          case None => ()
          case Some(decl) => {
            if (decl.arguments.length != predicate.arguments.length) {
              errors.error(predicate, s"Invalid number of arguments passed to '${predicate.predicateName}'")
            } else {
              for ((defn, arg) <- decl.arguments zip predicate.arguments) {
                assertType(errors, arg, defn.valueType)
              }
            }
          }
        }
      }

      case unfolding: ResolvedUnfolding => {
        checkExpression(errors, unfolding.predicate)
        checkExpression(errors, unfolding.expr)
      }

      case member: ResolvedMember => checkExpression(errors, member.parent)

      case index: ResolvedArrayIndex => {
        checkExpression(errors, index.array)
        checkExpression(errors, index.index)

        index.array.valueType match {
          case _: ResolvedArray => ()
          case t => errors.error(index.array, "Expected array type, encountered '" + t.name + "'")
        }

        assertType(errors, index.index, IntType)
      }

      case ar: ResolvedArithmetic => {
        checkExpression(errors, ar.left)
        checkExpression(errors, ar.right)
        assertType(errors, ar.left, IntType)
        assertType(errors, ar.right, IntType)
      }

      case comp: ResolvedComparison => {
        checkExpression(errors, comp.left)
        checkExpression(errors, comp.right)
        comp.operation match {
          case EqualTo | NotEqualTo =>
            assertEquality(errors, comp.left, comp.right)
          case NotEqualTo | LessThan | GreaterThan | GreaterThanOrEqualTo | LessThanOrEqualTo =>
            assertComparison(errors, comp.left, comp.right)
        }
      }

      case ternary: ResolvedTernary => {
        checkExpression(errors, ternary.condition)
        checkExpression(errors, ternary.ifTrue)
        checkExpression(errors, ternary.ifFalse)
        assertType(errors, ternary.condition, BoolType)

        assertSmall(errors, ternary.ifTrue)
        assertSmall(errors, ternary.ifFalse)
        assertEquivalent(errors, ternary.ifTrue, ternary.ifFalse)
      }

      case quant: ResolvedBoundedQuantified => {
        checkExpression(errors, quant.lowerBound)
        checkExpression(errors, quant.upperBound)
        checkExpression(errors, quant.body)
        assertType(errors, quant.lowerBound, IntType)
        assertType(errors, quant.upperBound, IntType)
        assertType(errors, quant.body, BoolType)
        val qName = quant.variable.name
        if (ExpressionVisitor.collectVariables(quant.lowerBound).contains(qName))
          errors.error(quant.lowerBound, s"Lower bound must not reference '$qName'")
        if (ExpressionVisitor.collectVariables(quant.upperBound).contains(qName))
          errors.error(quant.upperBound, s"Upper bound must not reference '$qName'")
      }

      case logical: ResolvedLogical => {
        checkExpression(errors, logical.left)
        checkExpression(errors, logical.right)
        assertType(errors, logical.left, BoolType)
        assertType(errors, logical.right, BoolType)
      }

      case deref: ResolvedDereference => {
        checkExpression(errors, deref.value)
        deref.value.valueType match {
          case ResolvedPointer(_) => ()
          case typ => errors.error(deref, "Dereferencing non-pointer type '" + typ.name + "'")
        }
      }

      case not: ResolvedNot => {
        checkExpression(errors, not.value)
        assertType(errors, not.value, BoolType)
      }

      case negate: ResolvedNegation => {
        checkExpression(errors, negate.value)
        assertType(errors, negate, IntType)
      }

      case alloc: ResolvedAlloc => assertAlloc(errors, alloc, alloc.memberType)

      case alloc: ResolvedAllocArray => {
        checkExpression(errors, alloc.length)
        assertAlloc(errors, alloc, alloc.memberType)
        assertType(errors, alloc.length, IntType)
      }

      case length: ResolvedLength => {
        checkExpression(errors, length.array)
        length.array.valueType match {
          case _: ResolvedArray => ()
          case other => {
            errors.error(length, "Expected array type, encountered '" + other.name + "'")
          }
        }
      }

      case acc: ResolvedAccessibility => {
        // Disregard the actual type of the field, just make sure it is a field/deref
        assertField(errors, acc.field)
        acc.permission.foreach(assertPermissionExpression(errors, _))
      }

      case _: ResolvedResult |
        _: ResolvedImprecision |
        _: ResolvedString |
        _: ResolvedChar |
        _: ResolvedInt |
        _: ResolvedBool |
        _: ResolvedNull => ()
    }
  }

  def assertAlloc(errors: ErrorSink, stmt: ResolvedExpression, typ: ResolvedType): Unit = {
    if (!nonVoidType(typ)) {
      errors.error(stmt, "Invalid type: " + typ.name)
    }
  }

  def assertSmall(errors: ErrorSink, value: ResolvedExpression): Unit = {
    if (!smallType(value.valueType))
      errors.error(value, "Type '" + value.valueType.name + "' is not small")
  }

  val FIELD_ERROR = "Subject of acc() expression must be a field or dereference"
  
  def assertField(errors: ErrorSink, expr: ResolvedExpression): Unit = {
    // Top-level must not be simply a variable, but can contain a nested variable
    expr match {
      case _: ResolvedVariableRef | _: ResolvedResult => errors.error(expr, FIELD_ERROR)
      case _ => assertFieldInner(errors, expr)
    }
  }

  def assertFieldInner(errors: ErrorSink, expr: ResolvedExpression): Unit = {
    expr match {
      case _: ResolvedVariableRef | _: ResolvedResult => ()
      case member: ResolvedMember => assertFieldInner(errors, member.parent)
      case deref: ResolvedDereference => assertFieldInner(errors, deref.value)
      case _ => errors.error(expr, FIELD_ERROR)
    }
  }

  // Before, only 1 or int / int were allowed, no 
  // mathematical expressions or variables were supported.
  // Ensure permissions only has literals and integer typed variables
  // If permissions is all literals, compute the exact value and ensure validity
  def assertPermissionExpression(errors: ErrorSink, perm: ResolvedExpression): Unit =
    permissionVariables(perm) match {
      case None            => errors.error(perm, "Invalid permission expression")
      case Some(Nil)       => assertConstantPermission(errors, perm)
      case Some(variables) =>
        variables.foreach(assertType(errors, _, IntType))
        if (hasDivisionByZero(perm))
          errors.error(perm, "Invalid permission expression (division by zero)")
    }
  
  // Makes a list of all valid variables (disregards literals)
  // Used to ensure all variables are valid later
  private def permissionVariables(expr: ResolvedExpression): Option[List[ResolvedVariableRef]] =
    expr match {
      case _: ResolvedInt                => Some(Nil) // Nil is an empty list
      case variable: ResolvedVariableRef => Some(List(variable))
      case arith: ResolvedArithmetic =>
        for {
          left <- permissionVariables(arith.left)
          right <- permissionVariables(arith.right)
        } yield left.concat(right)
      case _ => None
    }

  // Do not apply this function to fractions within an expression 
  // A 3/2 is not a valid int / int by itself but in an expression it could be valid
  private def assertConstantPermission(errors: ErrorSink, perm: ResolvedExpression): Unit =
    Permissions.evaluate(perm) match {
      case None =>
        errors.error(perm, "Invalid permission expression (division by zero)")
      case Some(amount) if amount < Rational.zero || amount > Rational.one =>
        errors.error(perm, s"Permission amount must be between 0 and 1, but was $amount")
      case Some(amount) if !(amount.numerator.isValidInt && amount.denominator.isValidInt) =>
        errors.error(perm, s"Permission amount $amount is too large to represent")
      case Some(_) => ()
    }

  // Ensure no fractions can be divided by zero
  private def hasDivisionByZero(expr: ResolvedExpression): Boolean =
    expr match {
      case arith: ResolvedArithmetic =>
        val dividesByZero =
          arith.operation == ArithmeticOperation.Divide &&
            Permissions.evaluate(arith.right).contains(Rational.zero)
        dividesByZero || hasDivisionByZero(arith.left) || hasDivisionByZero(arith.right)
      case _ => false
    }

  def assertEquivalent(errors: ErrorSink, left: ResolvedExpression, right: ResolvedExpression): Unit = {
    assertNonVoid(errors, left)
    assertType(errors, right, left.valueType)
  }

  def assertEquality(errors: ErrorSink, left: ResolvedExpression, right: ResolvedExpression): Unit = {
    // "Operators == and != apply to types int, bool, char, t [], and t *"
    if (assertValidEquality(errors, left) && assertValidEquality(errors, right))
      assertEquivalent(errors, left, right)
  }

  def assertValidEquality(errors: ErrorSink, value: ResolvedExpression): Boolean = {
    value.valueType match {
      case UnknownType | IntType | BoolType | CharType | NullType | ResolvedArray(_) | ResolvedPointer(_) => true
      case other => {
        errors.error(value, "Invalid value, expected int, bool, char, array, or pointer, but encountered '" + other.name + "'")
        false
      }
    }
  }

  def assertComparison(errors: ErrorSink, left: ResolvedExpression, right: ResolvedExpression) = {
    // "Operators <, <=, >=, and > apply to types int and char"
    if (assertValidComparison(errors, left) && assertValidComparison(errors, right))
      assertEquivalent(errors, left, right)
  }

  def assertValidComparison(errors: ErrorSink, value: ResolvedExpression) = {
    value.valueType match {
      case UnknownType | IntType | CharType => true
      case other => {
        errors.error(value, "Invalid value, expected int or char but encountered '" + other.name + "'")
        false
      }
    }
  }

  def assertNonVoid(errors: ErrorSink, expr: ResolvedExpression): Unit = {
    if (expr.valueType == VoidType) {
      errors.error(expr, "Invalid value: void type")
    }
  }

  def assertType(errors: ErrorSink, expr: ResolvedExpression, expectedType: ResolvedType): Unit = {
    if (!expectedType.isEquivalent(expr.valueType)) {
      errors.error(expr, s"Invalid value: expected type '${expectedType.name}' but encountered '${expr.valueType.name}'")
    }
  }

  def compatibleArguments(initial: List[ResolvedVariable], current: List[ResolvedVariable]): Boolean = {
    return initial.length == current.length &&
      initial.zip(current).forall { case (iArg, cArg) => iArg.valueType.isEquivalent(cArg.valueType) }
  }

  def validDefinitionType(t: ResolvedType): Boolean = smallType(t) && nonVoidType(t)

  def smallType(t: ResolvedType): Boolean = {
    t match {
      case _: ResolvedStructType => false
      case _ => true
    }
  }

  def nonVoidType(t: ResolvedType): Boolean = {
    t match {
      case ResolvedPointer(valueType) => nonVoidType(valueType)
      case ResolvedArray(valueType) => nonVoidType(valueType)
      case NullType | VoidType => false
      case _ => true
    }
  }
}