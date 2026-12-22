module

public section

namespace Veir.Data

namespace FeltSemantics

/-- Reduce an integer to its canonical representative modulo `p`. -/
def reduce (p : Nat) (value : Int) : Nat :=
  (value % (p : Int)).toNat

/-- Addition of canonical field representatives. -/
def add (p lhs rhs : Nat) : Nat :=
  (lhs + rhs) % p

/-- Subtraction of field representatives, returning a canonical representative. -/
def sub (p lhs rhs : Nat) : Nat :=
  reduce p (Int.ofNat lhs - Int.ofNat rhs)

/-- Multiplication of canonical field representatives. -/
def mul (p lhs rhs : Nat) : Nat :=
  (lhs * rhs) % p

/-- Negation of a field representative, returning a canonical representative. -/
def neg (p value : Nat) : Nat :=
  reduce p (-Int.ofNat value)

end FeltSemantics

end Veir.Data
