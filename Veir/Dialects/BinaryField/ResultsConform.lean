module

public import Veir.Interpreter.ResultsConform

import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.Basic
import all Veir.Dialects.BinaryField.OpInfo

public section

/-!
# The results of the `binary_field` operations conform to their types

A `binary_field` operation that succeeds has one result type `!binary_field.elem<n, f>` and returns
one integer of bitwidth `n`.
-/

namespace Veir

/-- The results of a successful `binary_field` operation conform to its result types. -/
theorem arrayConforms_of_interpretOp'_binary_field_eq_ok {binaryFieldOp : Binary_Field}
    {properties : propertiesOf (OpCode.binary_field binaryFieldOp)} {resultTypes : Array TypeAttr}
    {operands vals : Array RuntimeValue} {blockOperands : Array BlockPtr}
    {mem mem' : MemoryState} {layout : DataLayout} {act : Option ControlFlowAction}
    (h : interpretOp' (.binary_field binaryFieldOp) properties resultTypes operands blockOperands
      mem layout = .ok (vals, mem', act)) :
    RuntimeValue.ArrayConforms vals resultTypes := by
  obtain ⟨types⟩ := resultTypes
  simp only [interpretOp', Binary_Field.interpretOp'] at h
  split at h <;> grind [RuntimeValue.ArrayConforms, RuntimeValue.Conforms]

/-- The results of a CTree run of every `binary_field` opcode conform to their types. -/
theorem OpCode.resultsConform_binary_field (binaryFieldOp : Binary_Field) :
    OpCode.ResultsConform (.binary_field binaryFieldOp) := by
  refine OpCode.resultsConform_def.mpr fun ctx op opIn hType _ _ _ _ _ _ _ h => ?_
  rw [OperationPtr.interpretCTree_def!, OperationPtr.getOpType!_eq_getOpType opIn, hType] at h
  simp only [CTree.interpretOp', CTree.MayReturn.monadLift_iff] at h
  exact arrayConforms_of_interpretOp'_binary_field_eq_ok h

instance (binaryFieldOp : Binary_Field) : ResultsConform (.binary_field binaryFieldOp) :=
  ⟨OpCode.resultsConform_binary_field binaryFieldOp⟩

end Veir

end
