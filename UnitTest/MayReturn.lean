module

import Veir.Interpreter.MayReturn

/-!
# Tests for `CTree.MayReturnWith`

Each group pins one contract of `Veir/Interpreter/MayReturn.lean` on a small tree. Each negative
case is a theorem or example whose type is a negation.
-/

open CTree Veir Veir.CTree

namespace MayReturnTest

variable {EIn CIn : Type} {E : EIn → Type} {C : CIn → Type}

/-- An effect with one question and a Boolean answer. -/
abbrev BoolE : Unit → Type := fun _ => Bool

/-- Trees that may ask a Boolean question, fail or be undefined. -/
abbrev AskTree (C : CIn → Type) (α : Type) := CTree (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) C α

/-- Ask the Boolean question. -/
def ask : AskTree C Bool := CTree.trigger (SubE := BoolE) ()

/-- Only the answer `true` to the Boolean question is permitted. -/
def onlyTrue : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) → (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e → Prop
  | .inl _, b => b = true
  | .inr _, _ => True

/-! ## Failure and undefined behavior return nothing under every answer restriction -/

example (answers : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) → (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e → Prop)
    (r : Nat) : ¬ MayReturnWith answers (fail : AskTree C Nat) r := by
  simp

example (answers : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) → (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e → Prop)
    (r : Nat) : ¬ MayReturnWith answers (ub : AskTree C Nat) r := by
  simp

/-! ## Restricting the answers removes the results of the other answers -/

theorem not_ask_onlyTrue_false : ¬ MayReturnWith onlyTrue (ask (C := C)) false := by
  simp [ask, onlyTrue]

end MayReturnTest
