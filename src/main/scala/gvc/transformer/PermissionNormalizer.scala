package gvc.transformer
import gvc.analyzer._
import viper.silver.utility.Common.Rational

// Rewrite any expression as one fraction
object PermissionNormalizer {
  def normalize(
      input: ResolvedExpression,
      convertVariable: ResolvedVariableRef => IR.Expression
  ): IR.Expression = {
    // a fraction is ultimately what is returned
    def divide(num: Term, den: Term): IR.Expression =
      new IR.Binary(
        IR.BinaryOp.Divide,
        num.toIR(convertVariable),
        den.toIR(convertVariable),
        input // used for metadata analysis later
      )

    Permissions.evaluate(input) match {
      case Some(amount) if amount == Rational.one => // make '1' instead of '1 / 1', because Silver wants it as a '1'
        new IR.IntLit(1, input)
      case Some(amount) =>
        divide(Literal(amount.numerator.toInt), Literal(amount.denominator.toInt))
      case None => // Permissions.evaluate returns None if it has variables
        val fraction = toFraction(input)
        divide(fraction.num, fraction.den)
    }
  }

  // turn a mathematical expression into one fraction
  private def toFraction(input: ResolvedExpression): Fraction =
    input match {
      case int: ResolvedInt         => Fraction(Literal(int.value), Literal(1))
      case ref: ResolvedVariableRef => Fraction(Variable(ref), Literal(1))
      case arith: ResolvedArithmetic => // runtime will catch divide by 0 errors
        val left = toFraction(arith.left)
        val right = toFraction(arith.right)
        arith.operation match {
          case ArithmeticOperation.Add      => left + right // same as left.+(right)
          case ArithmeticOperation.Subtract => left - right
          case ArithmeticOperation.Multiply => left * right
          case ArithmeticOperation.Divide   => left / right
        }
      case _ =>
        throw new TransformerException("Invalid permission expression")
    }

  // Fraction arithemtic rules
  private case class Fraction(num: Term, den: Term) {
    def +(other: Fraction) = Fraction(num * other.den + other.num * den, den * other.den)
    def -(other: Fraction) = Fraction(num * other.den - other.num * den, den * other.den)
    def *(other: Fraction) = Fraction(num * other.num, den * other.den)
    def /(other: Fraction) = Fraction(num * other.den, den * other.num)
  }

  // IR rules for terms
  private sealed trait Term {
    def +(other: Term): Term = combine(IR.BinaryOp.Add, other)(_ + _)
    def -(other: Term): Term = combine(IR.BinaryOp.Subtract, other)(_ - _)

    def *(other: Term): Term =
      (this, other) match {
        case (Literal(1), _) => other
        case (_, Literal(1)) => this
        case _               => combine(IR.BinaryOp.Multiply, other)(_ * _)
      }

    private def combine(op: IR.BinaryOp, other: Term)(compute: (Long, Long) => Long): Term =
      (this, other) match {
        case (Literal(a), Literal(b)) if compute(a, b).isValidInt => Literal(compute(a, b).toInt)
        case _                                                     => Operation(op, this, other)
      }

    def toIR(convertVariable: ResolvedVariableRef => IR.Expression): IR.Expression =
      this match {
        case Literal(value)             => new IR.IntLit(value)
        case Variable(ref)              => convertVariable(ref)
        case Operation(op, left, right) =>
          new IR.Binary(op, left.toIR(convertVariable), right.toIR(convertVariable))
      }
  }

  private case class Literal(value: Int) extends Term
  private case class Variable(ref: ResolvedVariableRef) extends Term
  private case class Operation(op: IR.BinaryOp, left: Term, right: Term) extends Term
}
