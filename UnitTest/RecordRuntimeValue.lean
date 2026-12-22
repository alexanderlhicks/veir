module

import Veir.Interpreter.Refinement.Lemmas
meta import Veir.Interpreter.Refinement.Lemmas

/-!
# Record runtime values

Tests for `RuntimeValue.record`: conformance to LLVM struct types, refinement, the greatest
lower bound `RuntimeValue.glb?`, and printing.
-/

public section

namespace Veir

private def i32 (n : Int) : RuntimeValue := .int 32 (.val (BitVec.ofInt 32 n))

private def i8 (n : Int) : RuntimeValue := .int 8 (.val (BitVec.ofInt 8 n))

private def i32Poison : RuntimeValue := .int 32 .poison

private def i32Type : Attribute := .integerType (IntegerType.signless 32)

private def i8Type : Attribute := .integerType (IntegerType.signless 8)

/-- `!llvm.struct<(i32, i8)>` -/
private def pairStruct : LLVM.StructType :=
  { name := none, packed := false, body := #[i32Type, i8Type] }

private def pairType : TypeAttr := .of LLVM.StructType pairStruct

/-- `!llvm.struct<(i32, !llvm.struct<(i32, i8)>)>` -/
private def nestedType : TypeAttr :=
  .of LLVM.StructType
    { name := none, packed := false, body := #[i32Type, .llvmStructType pairStruct] }

/-! ## Conformance to LLVM struct types

A record conforms to a struct type when it has one member for each member type of the body, in
order, and each member conforms to its member type. -/

#guard (RuntimeValue.record #[i32 1, i8 7]).Conforms pairType
#guard (RuntimeValue.record #[i32Poison, i8 7]).Conforms pairType
#guard (RuntimeValue.record #[i32 2, .record #[i32 1, i8 7]]).Conforms nestedType
#guard (RuntimeValue.record #[i32 1, i8 7]).Conforms
  (.of LLVM.StructType { pairStruct with name := some "S".toUTF8, packed := true })
#guard (RuntimeValue.record #[]).Conforms
  (.of LLVM.StructType { name := none, packed := false, body := #[] })

/-! Missing, extra, wrongly typed or reordered members, and mismatched kinds, do not conform.
The extra member `i0` conforms to `default : Attribute`, so only the size equation rejects it. -/

#guard ¬ (RuntimeValue.record #[i32 1]).Conforms pairType
#guard ¬ (RuntimeValue.record #[i32 1, i8 7, .int 0 (.val 0)]).Conforms pairType
#guard ¬ (RuntimeValue.record #[i32 1, i32 7]).Conforms pairType
#guard ¬ (RuntimeValue.record #[i8 7, i32 1]).Conforms pairType
#guard ¬ (RuntimeValue.record #[i32 2, .record #[i32 1]]).Conforms nestedType
#guard ¬ (RuntimeValue.record #[i32 2, i32 1, i8 7]).Conforms nestedType
#guard ¬ (RuntimeValue.record #[i32 1]).Conforms (.of IntegerType (IntegerType.signless 32))
#guard ¬ (i32 1).Conforms pairType
#guard ¬ (RuntimeValue.tensor #[2] #[i32 1, i8 7]).Conforms pairType
#guard ¬ (RuntimeValue.record #[i32 1]).Conforms
  (.of LLVM.StructType { name := none, packed := false, body := #[.unitAttr {}] })

/-! Operand conformance to a struct type simplifies to a record with conforming members. -/

example (operands : Array RuntimeValue) (t : LLVM.StructType) :
    RuntimeValue.ArrayConforms operands #[.of LLVM.StructType t] ↔
    ∃ members,
      (members.size = t.body.size ∧
        ∀ i : Fin members.size, ∃ h : t.body[i.val]!.isType,
          RuntimeValue.Conforms members[i] ⟨t.body[i.val]!, h⟩) ∧
      operands = #[.record members] := by
  simp

/-! ## Refinement

Records refine when they have the same number of members and the members refine pointwise. The
value `default : RuntimeValue` refines the extra poison member `i0`, so only the size equation
rejects it. -/

example : RuntimeValue.record #[.int 32 .poison, i8 7] ⊒ .record #[i32 1, i8 7] := by
  simp [i32, Data.LLVM.Int.isRefinedBy_eq]

example : ¬ (RuntimeValue.record #[i32 1, i8 7] ⊒ .record #[.int 32 .poison, i8 7]) := by
  simp [i32, Data.LLVM.Int.isRefinedBy_eq]

example : ¬ (RuntimeValue.record #[i32 1] ⊒ .record #[i32 1, i8 7]) := by
  simp [RuntimeValue.arrayIsRefinedBy]

example : ¬ (RuntimeValue.record #[i32 1, .int 0 .poison] ⊒ .record #[i32 1]) := by
  simp [RuntimeValue.arrayIsRefinedBy]

example : ¬ (RuntimeValue.record #[i32 1] ⊒ .tensor #[1] #[i32 1]) := by
  simp

/-! ## Greatest lower bound

`glb?` meets records member by member, and is `none` on a size mismatch or on conflicting
defined members. -/

#guard RuntimeValue.glb? (.record #[i32Poison, i8 7]) (.record #[i32 1, i8 7]) =
  some (.record #[i32 1, i8 7])
#guard RuntimeValue.glb? (.record #[i32 1, i8 7]) (.record #[i32 2, i8 7]) = none
#guard RuntimeValue.glb? (.record #[i32 1]) (.record #[i32 1, i8 7]) = none
#guard RuntimeValue.glb? (.record #[i32 1]) (.tensor #[1] #[i32 1]) = none

/-! ## Printing

A record prints as its members in order, separated by commas, inside braces. -/

#guard toString (RuntimeValue.record #[i32 1, .record #[.int 8 .poison]]) =
  "{0x00000001#32,{poison}}"

/-! ## Axioms

The refinement order, its greatest lower bound and the record characterizations use only the
standard axioms. -/

/--
info: 'Veir.RuntimeValue.isRefinedBy_refl' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isRefinedBy_refl

/--
info: 'Veir.RuntimeValue.isRefinedBy_trans' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isRefinedBy_trans

/--
info: 'Veir.RuntimeValue.isRefinedBy_antisymm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isRefinedBy_antisymm

/--
info: 'Veir.RuntimeValue.Conforms.of_isRefinedBy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.of_isRefinedBy

/--
info: 'Veir.RuntimeValue.glb?_isRefinedBy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.glb?_isRefinedBy

/--
info: 'Veir.RuntimeValue.glb?_greatest' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.glb?_greatest

/--
info: 'Veir.RuntimeValue.isRefinedBy_record_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isRefinedBy_record_iff

/--
info: 'Veir.RuntimeValue.record_isRefinedBy_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.record_isRefinedBy_iff

/--
info: 'Veir.RuntimeValue.Conforms.llvmStructType' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.llvmStructType

/--
info: 'Veir.RuntimeValue.Conforms.record' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.record

end Veir

end
