package gvc.weaver

import gvc.transformer.IR

object OverflowGuard {
  def check(exprs: IR.Expression*): Seq[IR.Op] =
    any(exprs.map(overflows): _*) match {
      case lit: IR.BoolLit if !lit.value => Seq.empty
      case condition =>
        val guard = new IR.If(condition)
        guard.ifTrue ++= Seq(new IR.Error(new IR.StringLit("Permission amount overflow")))
        Seq(guard)
    }

  private def overflows(expr: IR.Expression): IR.Expression = expr match {
    case bin: IR.Binary =>
      any(
        overflows(bin.left),
        overflows(bin.right),
        operationOverflows(bin.operator, bin.left, bin.right))
    case neg: IR.Unary if neg.operator == IR.UnaryOp.Negate =>
      any(overflows(neg.operand), equal(neg.operand, min))
    case _ => falseLit
  }

  private def operationOverflows(op: IR.BinaryOp, a: IR.Expression, b: IR.Expression): IR.Expression =
    op match {
      case IR.BinaryOp.Add =>
        any(
          all(greater(b, zero), greater(a, minus(max, b))),
          all(less(b, zero), less(a, minus(min, b))))
      case IR.BinaryOp.Subtract =>
        any(
          all(less(b, zero), greater(a, plus(max, b))),
          all(greater(b, zero), less(a, plus(min, b))))
      case IR.BinaryOp.Multiply =>
        any(
          all(greater(a, zero), greater(b, zero), greater(a, divide(max, b))),
          all(greater(a, zero), lessOrEqual(b, zero), less(b, divide(min, a))),
          all(lessOrEqual(a, zero), greater(b, zero), less(a, divide(min, b))),
          all(less(a, zero), lessOrEqual(b, zero), less(b, divide(max, a))))
      case IR.BinaryOp.Divide =>
        any(equal(b, zero), all(equal(a, min), equal(b, new IR.IntLit(-1))))
      case _ => falseLit
    }

  private def max = new IR.IntLit(Int.MaxValue)
  private def min = new IR.IntLit(Int.MinValue)
  private def zero = new IR.IntLit(0)
  private def falseLit = new IR.BoolLit(false)

  private def plus(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.Add, a, b)
  private def minus(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.Subtract, a, b)
  private def divide(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.Divide, a, b)
  private def equal(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.Equal, a, b)
  private def less(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.Less, a, b)
  private def lessOrEqual(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.LessOrEqual, a, b)
  private def greater(a: IR.Expression, b: IR.Expression) = binary(IR.BinaryOp.Greater, a, b)

  private def all(exprs: IR.Expression*): IR.Expression =
    exprs.reduce(binary(IR.BinaryOp.And, _, _))

  private def any(exprs: IR.Expression*): IR.Expression =
    exprs.reduceOption(binary(IR.BinaryOp.Or, _, _)).getOrElse(falseLit)

  private def binary(op: IR.BinaryOp, left: IR.Expression, right: IR.Expression): IR.Expression =
    (op, left, right) match {
      case (IR.BinaryOp.And, l: IR.BoolLit, r) => if (l.value) r else l
      case (IR.BinaryOp.And, l, r: IR.BoolLit) => if (r.value) l else r
      case (IR.BinaryOp.Or, l: IR.BoolLit, r)  => if (l.value) l else r
      case (IR.BinaryOp.Or, l, r: IR.BoolLit)  => if (r.value) r else l
      case (_, l: IR.IntLit, r: IR.IntLit) =>
        evaluate(op, l.value.toLong, r.value.toLong).getOrElse(new IR.Binary(op, l, r))
      case _ => new IR.Binary(op, left, right)
    }

  private def evaluate(op: IR.BinaryOp, a: Long, b: Long): Option[IR.Expression] = {
    def intLit(value: Long) = if (value.isValidInt) Some(new IR.IntLit(value.toInt)) else None
    op match {
      case IR.BinaryOp.Add              => intLit(a + b)
      case IR.BinaryOp.Subtract         => intLit(a - b)
      case IR.BinaryOp.Multiply         => intLit(a * b)
      case IR.BinaryOp.Divide if b != 0 => intLit(a / b)
      case IR.BinaryOp.Equal            => Some(new IR.BoolLit(a == b))
      case IR.BinaryOp.NotEqual         => Some(new IR.BoolLit(a != b))
      case IR.BinaryOp.Less             => Some(new IR.BoolLit(a < b))
      case IR.BinaryOp.LessOrEqual      => Some(new IR.BoolLit(a <= b))
      case IR.BinaryOp.Greater          => Some(new IR.BoolLit(a > b))
      case IR.BinaryOp.GreaterOrEqual   => Some(new IR.BoolLit(a >= b))
      case _                            => None
    }
  }
}
