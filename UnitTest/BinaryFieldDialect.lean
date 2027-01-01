import Veir.Dialects.ResultsConform
import Veir.Dialects.Monotonicity

/-!
# Tests of the `binary_field` dialect

The flags of `binary_field.add` and the axioms of the instances of the opcodes.
-/

namespace Veir

/-! ## Flags -/

-- `add` has no memory effect and is commutative.
#guard OpCode.getEffects (.binary_field .add) (default : Unit) == .none
#guard OpCode.isCommutative (.binary_field .add)

/-! ## Axioms -/

-- The `ResultsConform` and `InterpretOp'Monotone` instances of the opcodes depend only on the
-- standard axioms of Lean.
theorem binary_field_resultsConform_interpretOp'Monotone_not_assumed (op : Binary_Field) :
    ResultsConform (.binary_field op) ∧ InterpretOp'Monotone (.binary_field op) :=
  ⟨inferInstance, inferInstance⟩

/--
info: 'Veir.binary_field_resultsConform_interpretOp'Monotone_not_assumed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binary_field_resultsConform_interpretOp'Monotone_not_assumed

-- The `InterpretCTreeMonotone` instance of the opcodes does not use
-- `OpCode.interpretCTree_monotone_assumed`.
theorem binary_field_interpretCTreeMonotone_not_assumed (op : Binary_Field) :
    InterpretCTreeMonotone (.binary_field op) :=
  inferInstance

/--
info: 'Veir.binary_field_interpretCTreeMonotone_not_assumed' depends on axioms: [propext,
CTree.Sim, Classical.choice, Quot.sound, CTree.Sim.ub]
-/
#guard_msgs (whitespace := lax) in
#print axioms binary_field_interpretCTreeMonotone_not_assumed

end Veir
