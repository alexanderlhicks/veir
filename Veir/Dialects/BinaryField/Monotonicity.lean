module

public import Veir.Interpreter.Lemmas
public import Veir.Interpreter.CTreePrimitiveRefinement

import all Veir.Interpreter.CTreeInterpreter

public section

/-!
# Monotonicity of the `binary_field` operations

The interpreter has no arm for the `binary_field` operations, so interpreting one fails. In
`Interp` any outcome refines a failing source. In CTrees a failure is undefined behavior, so any
target simulates a failing source.
-/

namespace Veir

/-- Every `binary_field` opcode is monotone in its operands and its memory. -/
instance binary_field_monotone (binaryFieldOp : Binary_Field) :
    InterpretOp'Monotone (.binary_field binaryFieldOp) where
  monotone _ _ _ _ _ _ _ _ _ := by simp [interpretOp', Interp.isRefinedBy]

/-- Every `binary_field` opcode is monotone in CTrees, with the results of the target typed. -/
theorem OpCode.interpretCTree_monotone_binary_field (binaryFieldOp : Binary_Field) :
    OpCode.interpretCTree_monotone (.binary_field binaryFieldOp) := by
  intro ctx op opIn hType _ _ _ _ _ _ _ _
  rw [OperationPtr.interpretCTree_def!, OperationPtr.interpretCTree_def!,
    OperationPtr.getOpType!_eq_getOpType opIn, hType]
  simp [CTree.interpretOp', interpretOp']

instance (binaryFieldOp : Binary_Field) : InterpretCTreeMonotone (.binary_field binaryFieldOp) :=
  ⟨OpCode.interpretCTree_monotone_binary_field binaryFieldOp⟩

end Veir

end
