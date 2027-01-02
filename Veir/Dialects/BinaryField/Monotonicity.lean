module

public import Veir.Interpreter.Lemmas
public import Veir.Interpreter.CTreePrimitiveRefinement

import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.Basic
import all Veir.Dialects.BinaryField.OpInfo
import Veir.Data.LLVM.Int.Lemmas
import Veir.Interpreter.Refinement.Lemmas
import Veir.Dialects.BinaryField.ResultsConform

public section

/-!
# Monotonicity of the `binary_field` operations

`binary_field.constant` does not read its operands. An operand of another operation that is not
poison is refined only by itself. A poison operand gives a poison result, which every result
refines. So each opcode is monotone in its operands. No opcode reads or writes the memory. In
CTrees an operation is the lift of its `Interp` result. So a run on refined operands simulates the
source run, and the results of the target conform to their types.
-/

open Veir.Data

namespace Veir

variable {n : Nat} {operands operands' : Array RuntimeValue}

/-- An array of two values is refined by the arrays of two values that refine them. -/
private theorem RuntimeValue.pair_isRefinedBy_iff {v w : RuntimeValue} {b : Array RuntimeValue} :
    #[v, w] ⊒ b ↔ ∃ v' w', b = #[v', w'] ∧ v ⊒ v' ∧ w ⊒ w' := by
  cases b; grind [arrayIsRefinedBy, List.eq_getElem_of_length_eq_two]

private theorem Binary_Field.unaryOp?_eq_some_iff {f : BitVec n → BitVec n} {res : LLVM.Int n} :
    Binary_Field.unaryOp? n f operands = some res ↔
      ∃ a, operands = #[.int n a] ∧ LLVM.Int.map f a = res := by
  grind [Binary_Field.unaryOp?]

/-- `unaryOp?` on a refined operand gives a refined result. -/
private theorem Binary_Field.unaryOp?_monotone {f : BitVec n → BitVec n} {res : LLVM.Int n}
    (h : operands ⊒ operands') (hOp : Binary_Field.unaryOp? n f operands = some res) :
    ∃ res', Binary_Field.unaryOp? n f operands' = some res' ∧ res ⊒ res' := by
  obtain ⟨a, rfl, rfl⟩ := Binary_Field.unaryOp?_eq_some_iff.mp hOp
  obtain ⟨x', rfl, hx⟩ := RuntimeValue.singleton_isRefinedBy_iff.mp h
  obtain ⟨a', rfl, ha⟩ := RuntimeValue.int_of_isRefinedBy hx
  exact ⟨_, Binary_Field.unaryOp?_eq_some_iff.mpr ⟨a', rfl, rfl⟩,
    LLVM.Int.map_isRefinedBy_map f ha⟩

private theorem Binary_Field.binaryOp?_eq_some_iff {f : BitVec n → BitVec n → BitVec n}
    {res : LLVM.Int n} :
    Binary_Field.binaryOp? n f operands = some res ↔
      ∃ a b, operands = #[.int n a, .int n b] ∧ LLVM.Int.map₂ f a b = res := by
  grind [Binary_Field.binaryOp?]

/-- `binaryOp?` on refined operands gives a refined result. -/
private theorem Binary_Field.binaryOp?_monotone {f : BitVec n → BitVec n → BitVec n}
    {res : LLVM.Int n} (h : operands ⊒ operands')
    (hOp : Binary_Field.binaryOp? n f operands = some res) :
    ∃ res', Binary_Field.binaryOp? n f operands' = some res' ∧ res ⊒ res' := by
  obtain ⟨a, b, rfl, rfl⟩ := Binary_Field.binaryOp?_eq_some_iff.mp hOp
  obtain ⟨x', y', rfl, hx, hy⟩ := RuntimeValue.pair_isRefinedBy_iff.mp h
  obtain ⟨a', rfl, ha⟩ := RuntimeValue.int_of_isRefinedBy hx
  obtain ⟨b', rfl, hb⟩ := RuntimeValue.int_of_isRefinedBy hy
  exact ⟨_, Binary_Field.binaryOp?_eq_some_iff.mpr ⟨a', b', rfl, rfl⟩,
    LLVM.Int.map₂_isRefinedBy_map₂ f ha hb⟩

/-- `result?` on refined operands gives a refined result. -/
private theorem Binary_Field.result?_monotone {binaryFieldOp : Binary_Field}
    {properties : propertiesOf binaryFieldOp} {type : BinaryFieldType}
    {res : LLVM.Int type.degree} (h : operands ⊒ operands')
    (hRes : Binary_Field.result? binaryFieldOp properties type operands = some res) :
    ∃ res', Binary_Field.result? binaryFieldOp properties type operands' = some res' ∧
      res ⊒ res' := by
  cases binaryFieldOp <;> simp only [Binary_Field.result?] at hRes ⊢ <;>
    grind [→ Binary_Field.unaryOp?_monotone, → Binary_Field.binaryOp?_monotone]

/-- Every `binary_field` opcode is monotone in its operands and its memory. -/
instance binary_field_monotone (binaryFieldOp : Binary_Field) :
    InterpretOp'Monotone (.binary_field binaryFieldOp) where
  monotone properties resultTypes operands operands' _ _ _ h hMem := by
    simp only [interpretOp', Binary_Field.interpretOp']
    split
    · next type _ _ =>
      cases hRes : Binary_Field.result? binaryFieldOp properties type operands <;>
        grind [→ Binary_Field.result?_monotone, OperationResult.isRefinedBy,
          ControlFlowAction.optionIsRefinedBy]
    · simp

/-- Every `binary_field` opcode is monotone in CTrees, with the results of the target typed. -/
theorem OpCode.interpretCTree_monotone_binary_field (binaryFieldOp : Binary_Field) :
    OpCode.interpretCTree_monotone (.binary_field binaryFieldOp) := by
  intro ctx op opIn hType _ sourceValues targetValues sourceMemory targetMemory _ hValues hMemory
  rw [OperationPtr.interpretCTree_def!, OperationPtr.interpretCTree_def!,
    OperationPtr.getOpType!_eq_getOpType opIn, hType]
  have hMonotone := interpretOp'_monotone (.binary_field binaryFieldOp)
    (op.getProperties! ctx.raw _) (op.getResultTypes! ctx.raw) _ _ (op.getSuccessors! ctx.raw)
    _ _ hValues hMemory
  simp only [CTree.interpretOp']
  cases hSource : interpretOp' (.binary_field binaryFieldOp) _ _ sourceValues _ sourceMemory with
  | fail _ => exact sim_fail _ _
  | ub _ => exact sim_ub _ _
  | ok result =>
    rw [hSource] at hMonotone
    obtain ⟨result', hTarget, hRefined⟩ := Interp.isRefinedBy_ok_target_iff.mp hMonotone
    simp only [hTarget, Sim.monadLift_ok, CTree.Sim.pure]
    exact ⟨hRefined, arrayConforms_of_interpretOp'_binary_field_eq_ok hTarget⟩

instance (binaryFieldOp : Binary_Field) : InterpretCTreeMonotone (.binary_field binaryFieldOp) :=
  ⟨OpCode.interpretCTree_monotone_binary_field binaryFieldOp⟩

end Veir

end
