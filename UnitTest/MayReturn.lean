module

import Veir.Interpreter.MayReturn

/-!
# Tests for `MayReturn` through `CTree.iter`

Each group pins one contract of `Veir/Interpreter/MayReturn.lean` on a small tree. Each negative
case is a theorem or example whose type is a negation.
-/

open CTree Veir Veir.CTree

namespace MayReturnTest

variable {EIn CIn : Type} {E : EIn → Type} {C : CIn → Type}

/-- A loop body that counts down to `0` and then exits with `7`. -/
def countdown (n : Nat) : CTree E C (Nat ⊕ Nat) :=
  if n = 0 then pure (.inr 7) else pure (.inl (n - 1))

/-- A loop body that counts down to `0` and then fails. -/
def failLater [ErrorE -< E] (n : Nat) : CTree E C (Nat ⊕ Nat) :=
  if n = 0 then fail else pure (.inl (n - 1))

/-- A loop body that exits with `0` from a state above `10` and otherwise acts as `countdown`. -/
def capped (n : Nat) : CTree E C (Nat ⊕ Nat) :=
  if 10 < n then pure (.inr 0) else countdown n

/-- A loop body that never exits. -/
def spin (n : Nat) : CTree E C (Nat ⊕ Nat) :=
  pure (.inl (n + 1))

/-- An effect with one question and a Boolean answer. -/
abbrev BoolE : Unit → Type := fun _ => Bool

/-- Trees that may ask a Boolean question, fail or be undefined. -/
abbrev AskTree (C : CIn → Type) (α : Type) := CTree (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) C α

/-- Ask the Boolean question. -/
def ask : AskTree C Bool := CTree.trigger (SubE := BoolE) ()

/-- A loop body that asks once per iteration and at `0` exits with `1` or `2` by the answer. -/
def askLoop (n : Nat) : AskTree C (Nat ⊕ Nat) := do
  let b ← ask
  if n = 0 then pure (.inr (if b then 1 else 2)) else pure (.inl (n - 1))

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

/-! ## A loop that counts down returns exactly the value of its exit branch -/

theorem countdown_iff (n r : Nat) : MayReturn (iter (countdown (E := E) (C := C)) n) r ↔ r = 7 := by
  constructor
  · intro h
    exact h.iter_induction (fun _ => True) (· = 7) trivial (fun _ _ _ _ => trivial)
      (fun a v _ hv => by grind [countdown])
  · rintro rfl
    induction n with
    | zero => exact (MayReturn.iter_iff _ _ _).mpr (.inl (by simp [countdown]))
    | succ n ih => exact (MayReturn.iter_iff _ _ _).mpr (.inr ⟨n, by simp [countdown], ih⟩)

/-! ## The finite chain of `iter_iff_star` can be given explicitly -/

example : MayReturn (iter (countdown (E := E) (C := C)) 2) 7 :=
  (MayReturn.iter_iff_star _ _ _).mpr
    ⟨0, .iter 2 1 0 (by simp [countdown]) (.iter 1 0 0 (by simp [countdown]) (.base 0)),
      by simp [countdown]⟩

/-! ## A loop invariant restricts the states from which the loop exits -/

-- From a state at most `10` the loop never reaches the exit with `0`.
theorem capped_eq_seven {n r : Nat} (hn : n ≤ 10)
    (h : MayReturn (iter (capped (E := E) (C := C)) n) r) : r = 7 :=
  h.iter_induction (· ≤ 10) (· = 7) hn (fun a b ha hb => by grind [capped, countdown])
    (fun a v ha hv => by grind [capped, countdown])

-- From a state above `10` the loop exits with `0`.
example : MayReturn (iter (capped (E := E) (C := C)) 11) 0 :=
  (MayReturn.iter_iff _ _ _).mpr (.inl (by simp [capped]))

/-! ## A loop whose body fails in a later iteration returns nothing -/

theorem not_failLater [ErrorE -< E] (r : Nat) :
    ¬ MayReturn (iter (failLater (E := E) (C := C)) 2) r := fun h =>
  h.iter_induction (fun _ => True) (fun _ => False) trivial (fun _ _ _ _ => trivial)
    (fun a v _ hv => by grind [failLater])

/-! ## A loop that never exits returns nothing: divergence is not a result -/

theorem not_spin (r : Nat) : ¬ MayReturn (iter (spin (E := E) (C := C)) 0) r := fun h =>
  h.iter_induction (fun _ => True) (fun _ => False) trivial (fun _ _ _ _ => trivial)
    (fun a v _ hv => by simp [spin] at hv)

-- No state at the end of a chain of loop steps exits.
example (r : Nat) :
    ¬ MayReturn (iter (spin (E := E) (C := C)) 0) r := by
  rw [MayReturn.iter_iff_star]
  simp [spin]

/-! ## An unanswered effect in a loop body gives one result for each answer -/

theorem askLoop_iff (r : Nat) : MayReturn (iter (askLoop (C := C)) 1) r ↔ r = 1 ∨ r = 2 := by
  rw [MayReturn.iter_iff]
  simp [askLoop, ask, Bind.bind, MayReturn.iter_iff askLoop 0, or_comm]

/-! ## Restricting the answers removes the results of the other answers -/

theorem askLoop_onlyTrue_iff (r : Nat) :
    MayReturnWith onlyTrue (iter (askLoop (C := C)) 1) r ↔ r = 1 := by
  rw [MayReturnWith.iter_iff]
  simp [askLoop, ask, Bind.bind, onlyTrue, MayReturnWith.iter_iff askLoop 0]

theorem not_askLoop_onlyTrue_two : ¬ MayReturnWith onlyTrue (iter (askLoop (C := C)) 1) 2 := by
  rw [askLoop_onlyTrue_iff]
  decide

theorem not_ask_onlyTrue_false : ¬ MayReturnWith onlyTrue (ask (C := C)) false := by
  simp [ask, onlyTrue]

end MayReturnTest
