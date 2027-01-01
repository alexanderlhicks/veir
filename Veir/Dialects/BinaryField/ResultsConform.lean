module

public import Veir.Interpreter.ResultsConform

import all Veir.Interpreter.CTreeInterpreter

public section

/-!
# The results of the `binary_field` operations conform to their types

The interpreter has no arm for the `binary_field` operations: interpreting one fails, so it
returns no results.
-/

namespace Veir

/-- The results of a CTree run of every `binary_field` opcode conform to their types. -/
theorem OpCode.resultsConform_binary_field (binaryFieldOp : Binary_Field) :
    OpCode.ResultsConform (.binary_field binaryFieldOp) := by
  refine OpCode.resultsConform_def.mpr fun ctx op opIn hType _ _ _ _ _ _ _ h => ?_
  rw [OperationPtr.interpretCTree_def!, OperationPtr.getOpType!_eq_getOpType opIn, hType] at h
  simp [CTree.interpretOp', interpretOp'] at h

instance (binaryFieldOp : Binary_Field) : ResultsConform (.binary_field binaryFieldOp) :=
  ⟨OpCode.resultsConform_binary_field binaryFieldOp⟩

end Veir

end
