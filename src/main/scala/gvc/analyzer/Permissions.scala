package gvc.analyzer
import viper.silver.utility.Common.Rational

// Compute exact permission value if possible
object Permissions {
  // Compute full permission if possible
  def evaluate(expr: ResolvedExpression): Option[Rational] =
    expr match {
      case int: ResolvedInt => Some(Rational(int.value, 1)) // everything in evaluate must be a rational to be combined
      case arith: ResolvedArithmetic =>
        (evaluate(arith.left), evaluate(arith.right)) match {
          case (Some(left), Some(right)) => applyOperation(arith.operation, left, right)
          case _                         => None
        }
      case _ => None // If a variable exists, cannot compute permission so return None
    }

  private def applyOperation(
      operation: ArithmeticOperation,
      left: Rational,
      right: Rational
  ): Option[Rational] =
    operation match {
      case ArithmeticOperation.Add      => Some(left + right)
      case ArithmeticOperation.Subtract => Some(left - right)
      case ArithmeticOperation.Multiply => Some(left * right)
      case ArithmeticOperation.Divide   => if (right == Rational.zero) None else Some(left / right)
    }
}
