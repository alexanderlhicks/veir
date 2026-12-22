module

public import Veir.IR.Attribute

/-!
# Fields of the LLZK `felt` dialect

A `FeltType` carries the name of the prime field of its values, or no name. `FeltType.prime?`
gives the modulus of each built-in field name, and `FeltType.ne_zero_of_prime?_eq_some` states
that this modulus is not zero. `Veir.Data.PrimeField` computes at every modulus that is not zero,
so the lemma lets an interpreter compute in a named field. `FeltType.IsCanonical` states that a
natural number is the canonical representative of an element of the named field.

The built-in names and their moduli are those of `Field::initKnownFields` in llzk-lib,
`lib/Util/Field.cpp`, lines 126 to 149, at the commit
https://github.com/project-llzk/llzk-lib/tree/77d393690e1b95163e5f9f73ec9d71d2601efac9
-/

public section

namespace Veir.FeltType

/--
The modulus of the built-in field that `type` names. An unnamed field and a name that is not
built in have no modulus.
-/
def prime? (type : FeltType) : Option Nat :=
  match type.fieldName with
  | none => none
  | some name =>
    if name = "bn254".toUTF8 then
      some 21888242871839275222246405745257275088548364400416034343698204186575808495617
    else if name = "bn128".toUTF8 then
      some 21888242871839275222246405745257275088548364400416034343698204186575808495617
    else if name = "grumpkin".toUTF8 then
      some 21888242871839275222246405745257275088696311157297823662689037894645226208583
    else if name = "babybear".toUTF8 then some 2013265921
    else if name = "goldilocks".toUTF8 then some 18446744069414584321
    else if name = "mersenne31".toUTF8 then some 2147483647
    else if name = "koalabear".toUTF8 then some 2130706433
    else none

/-- The modulus of a built-in field is not zero. -/
theorem ne_zero_of_prime?_eq_some {type : FeltType} {p : Nat} (h : type.prime? = some p) :
    p ≠ 0 := by
  grind [prime?]

/--
info: 'Veir.FeltType.ne_zero_of_prime?_eq_some' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ne_zero_of_prime?_eq_some

/--
`value` is the canonical representative of an element of the field that `type` names: the field
has a modulus `p`, and `value < p`. No value is canonical for a field without a modulus.
-/
def IsCanonical (type : FeltType) (value : Nat) : Prop :=
  match type.prime? with
  | some p => value < p
  | none => False

instance (type : FeltType) (value : Nat) : Decidable (type.IsCanonical value) :=
  match h : type.prime? with
  | none => isFalse (by simp [IsCanonical, h])
  | some p =>
    if hvalue : value < p then
      isTrue (by simp [IsCanonical, h, hvalue])
    else
      isFalse (by simp [IsCanonical, h, hvalue])

end Veir.FeltType

end
