module

import Veir.Interpreter.MayReturn

/-!
# Tests for `MayReturn` through `CTree.iter`, `CTree.interp`, `CTree.interp_mrec` and `CTree.mrec`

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

/-- `BoolE` is an effect with one question and a Boolean answer. -/
abbrev BoolE : Unit → Type := fun _ => Bool

/-- Trees that may ask a Boolean question, fail or be undefined. -/
abbrev AskTree (C : CIn → Type) (α : Type) := CTree (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) C α

/-- Ask the Boolean question. -/
def ask : AskTree C Bool := CTree.trigger (SubE := BoolE) ()

/-- A loop body that asks once per iteration and at `0` exits with `1` or `2` by the answer. -/
def askLoop (n : Nat) : AskTree C (Nat ⊕ Nat) := do
  let b ← ask
  if n = 0 then pure (.inr (if b then 1 else 2)) else pure (.inl (n - 1))

/-- Ask once and return `1` or `2` by the answer. -/
def askOnce : AskTree C Nat := do
  let b ← ask
  pure (if b then 1 else 2)

/-- Only the answer `true` to the Boolean question is permitted. -/
def OnlyTrue : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) → (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e → Prop
  | .inl _, b => b = true
  | .inr _, _ => True

/-- A handler that answers the Boolean question with `true` and passes the other effects on. -/
def answerTrue : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) →
    CTree (ErrorE ⊕ₑ UBE) C ((BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e)
  | .inl _ => pure true
  | .inr e => CTree.trigger (SubE := ErrorE ⊕ₑ UBE) e

/-- This tree chooses between `pure 9`, which has no events, and `askOnce`, which asks. -/
def pureOrAsk : AskTree (fun _ : Unit => Bool) Nat :=
  CTree.tau () fun b => if b then pure 9 else askOnce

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

-- The hypotheses of `capped_eq_seven` hold together: from `0` the loop returns `7`.
example : MayReturn (iter (capped (E := E) (C := C)) 0) 7 :=
  (MayReturn.iter_iff _ _ _).mpr (.inl (by simp [capped, countdown]))

-- From a state above `10` the loop exits with `0`.
example : MayReturn (iter (capped (E := E) (C := C)) 11) 0 :=
  (MayReturn.iter_iff _ _ _).mpr (.inl (by simp [capped]))

/-! ## A loop whose body fails in a later iteration returns nothing -/

theorem not_failLater [ErrorE -< E] (r : Nat) :
    ¬ MayReturn (iter (failLater (E := E) (C := C)) 2) r := fun h =>
  h.iter_induction (fun _ => True) (fun _ => False) trivial (fun _ _ _ _ => trivial)
    (fun a v _ hv => by grind [failLater])

-- The loop reaches state `0` after two steps, so the failure is not in the first iteration.
example [ErrorE -< E] :
    Rel.Star (fun a b => MayReturn (failLater (E := E) (C := C) a) (.inl b)) 2 0 :=
  .iter 2 1 0 (by simp [failLater]) (.iter 1 0 0 (by simp [failLater]) (.base 0))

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
    MayReturnWith OnlyTrue (iter (askLoop (C := C)) 1) r ↔ r = 1 := by
  rw [MayReturnWith.iter_iff]
  simp [askLoop, ask, Bind.bind, OnlyTrue, MayReturnWith.iter_iff askLoop 0]

theorem not_askLoop_onlyTrue_two : ¬ MayReturnWith OnlyTrue (iter (askLoop (C := C)) 1) 2 := by
  rw [askLoop_onlyTrue_iff]
  simp

theorem not_ask_onlyTrue_false : ¬ MayReturnWith OnlyTrue (ask (C := C)) false := by
  simp [ask, OnlyTrue]

/-! ## Permitting more answers keeps the results, and the converse fails -/

theorem ask_true_of_onlyTrue : MayReturnWith (fun _ _ => True) (ask (C := C)) true := by
  have h : MayReturnWith OnlyTrue (ask (C := C)) true := by simp [ask, OnlyTrue]
  apply h.mono
  simp

theorem not_onlyTrue_of_ask_false :
    ¬ (MayReturnWith (fun _ _ => True) (ask (C := C)) false →
      MayReturnWith OnlyTrue (ask (C := C)) false) := by
  simp [ask, OnlyTrue]

/-! ## `interp` with a failing handler returns only through paths without events -/

-- A tree whose every returning path meets an event has no result: `askOnce` asks on every path.
theorem not_interp_fail_askOnce (r : Nat) :
    ¬ MayReturn (interp (F := ErrorE ⊕ₑ UBE) (fun _ => fail) (askOnce (C := C))) r := by
  simp [askOnce, ask, Bind.bind]

-- A tree without events keeps its results.
theorem interp_fail_pure_iff (r : Nat) :
    MayReturn (interp (F := ErrorE ⊕ₑ UBE) (fun _ => fail) (pure 3 : AskTree C Nat)) r ↔
      r = 3 := by
  simp

-- A choice without events keeps the result of each of its branches.
theorem interp_fail_tau_iff (c : CIn) (f : C c → Nat) (r : Nat) :
    MayReturn (interp (F := ErrorE ⊕ₑ UBE) (fun _ => fail)
      (CTree.tau c (fun x => pure (f x)) : AskTree C Nat)) r ↔ ∃ x, r = f x := by
  simp

theorem not_interp_fail_pure_four :
    ¬ MayReturn (interp (F := ErrorE ⊕ₑ UBE) (fun _ => fail) (pure 3 : AskTree C Nat)) 4 := by
  rw [interp_fail_pure_iff]
  simp

-- A choice between a branch without events and a branch with an event keeps only the results of
-- the branch without events.
theorem interp_fail_pureOrAsk_iff (r : Nat) :
    MayReturn (interp (F := ErrorE ⊕ₑ UBE) (fun _ => fail) pureOrAsk) r ↔ r = 9 := by
  simp [pureOrAsk, askOnce, ask, Bind.bind]

-- Without the handler the branch with the event returns `1`.
example : MayReturn pureOrAsk 1 := by
  simp [pureOrAsk, askOnce, ask, Bind.bind]

theorem not_interp_fail_pureOrAsk_one :
    ¬ MayReturn (interp (F := ErrorE ⊕ₑ UBE) (fun _ => fail) pureOrAsk) 1 := by
  rw [interp_fail_pureOrAsk_iff]
  simp

/-! ## `interp` with a handler that answers one value returns the continuation's result on it -/

theorem interp_answerTrue_iff (r : Nat) :
    MayReturn (interp answerTrue (askOnce (C := C))) r ↔ r = 1 := by
  simp [askOnce, ask, answerTrue, Bind.bind]

theorem not_interp_answerTrue_two : ¬ MayReturn (interp answerTrue (askOnce (C := C))) 2 := by
  rw [interp_answerTrue_iff]
  simp

/-! ## An answer restriction on the handler's effects restricts the answers of the handled tree -/

/-- A handler that asks the Boolean question again, answers its negation and passes the other
effects on. -/
def answerNot : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) → AskTree C ((BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e)
  | .inl _ => do
    let b ← ask
    pure (!b)
  | .inr e => CTree.trigger (SubE := ErrorE ⊕ₑ UBE) e

-- With only `true` permitted for the outer question, the inner question is answered `false`.
theorem interp_answerNot_onlyTrue_iff (r : Nat) :
    MayReturnWith OnlyTrue (interp answerNot (askOnce (C := C))) r ↔ r = 2 := by
  rw [MayReturnWith.interp_iff]
  simp [askOnce, ask, answerNot, OnlyTrue, Bind.bind]

theorem not_interp_answerNot_onlyTrue_one :
    ¬ MayReturnWith OnlyTrue (interp answerNot (askOnce (C := C))) 1 := by
  rw [interp_answerNot_onlyTrue_iff]
  simp

/-! ## `interp CTree.trigger` keeps the results of a tree -/

theorem interp_trigger_askOnce_iff (r : Nat) :
    MayReturn (interp (F := CallE ⊕ₑ (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE))) CTree.trigger (askOnce (C := C)))
      r ↔ r = 1 ∨ r = 2 := by
  simp [askOnce, ask, Bind.bind, or_comm]

-- Lifting the effects of a loop keeps its results.
theorem interp_trigger_countdown_iff {FIn : Type} {F : FIn → Type} [E -< F] (n r : Nat) :
    MayReturn (interp (F := F) CTree.trigger (iter (countdown (E := E) (C := C)) n)) r ↔
      r = 7 := by
  rw [MayReturn.interp_trigger_iff, countdown_iff]

/-! ## With every answer permitted, `simp` reduces `trigger` and `interp CTree.trigger` -/

example {SubEIn : Type} {SubE : SubEIn → Type} [SubE -< E] (e : SubEIn) (r : SubE e) :
    MayReturnWith (fun _ _ => True) (CTree.trigger (E := E) (C := C) e) r := by
  simp

example {R FIn : Type} {F : FIn → Type} [E -< F] (t : CTree E C R) (r : R) :
    MayReturnWith (fun _ _ => True) (interp (F := F) CTree.trigger t) r ↔ MayReturn t r := by
  simp

/-! ## `failLater` fails at `0` -/

example [ErrorE -< E] : failLater (E := E) (C := C) 0 = fail := by
  simp [failLater]

/-! # Recursive handlers -/

/-- `NatE` is a call effect: a call on a natural number returns a natural number. -/
abbrev NatE : Nat → Type := fun _ => Nat

/-- Trees that may call, ask the Boolean question, fail or be undefined. -/
abbrev CallTree (C : CIn → Type) (α : Type) := CTree (NatE ⊕ₑ (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE))) C α

/-- Call on `n`. -/
def call (n : Nat) : CallTree C Nat := CTree.trigger (SubE := NatE) n

/-- A handler that returns `0` at `0` and otherwise calls `n - 1` and adds one. -/
def count (n : Nat) : CallTree C Nat :=
  if n = 0 then pure 0 else do
    let r ← call (n - 1)
    pure (r + 1)

/-- A handler that calls itself with the same argument. -/
def forever (n : Nat) : CallTree C Nat := call n

/-- A handler that counts down by calls and fails at `0`. -/
def failAt (n : Nat) : CallTree C Nat := if n = 0 then fail else call (n - 1)

/-- A handler that asks the Boolean question and returns `1` or `2` by the answer. -/
def asker (_ : Nat) : CallTree C Nat := do
  let b ← CTree.trigger (SubE := BoolE) ()
  pure (if b then 1 else 2)

/-- Call on `2`, then on `3`, and add the results. -/
def twoCalls : CallTree C Nat := do
  let a ← call 2
  let b ← call 3
  pure (a + b)

variable {answers : (e : Unit ⊕ (ErrorEIn ⊕ UBEIn)) → (BoolE ⊕ₑ (ErrorE ⊕ₑ UBE)) e → Prop}

/-! ## A recursive handler that terminates returns exactly one value -/

-- `count` has no effect besides its calls, so the result is the same under every restriction.
theorem mrec_count_iff (n r : Nat) : MayReturnWith answers (mrec (count (C := C)) n) r ↔ r = n := by
  induction n generalizing r <;> rw [MayReturnWith.mrec_iff] <;> simp_all [count, call, Bind.bind]

theorem not_mrec_count_three_four : ¬ MayReturn (mrec (count (C := C)) 3) 4 := by
  simp [← mayReturnWith_true_iff, mrec_count_iff]

-- The invariant principle with an invariant that depends on the call: a result is at most `n`.
theorem mrec_count_le {n r : Nat} (h : MayReturnWith answers (mrec (count (C := C)) n) r) :
    r ≤ n := by
  refine h.mrec_induction (fun n r => r ≤ n) fun i a => ?_
  cases i <;> simp +contextual [count, call, Bind.bind]

/-! ## A tree with two sequential calls returns exactly the combined result -/

-- Each call is answered by the one result of `mrec count` on its argument.
theorem interp_mrec_twoCalls_iff (r : Nat) :
    MayReturnWith answers (interp_mrec count (twoCalls (C := C))) r ↔ r = 5 := by
  simp only [twoCalls, Bind.bind]
  rw [MayReturnWith.interp_mrec_bind_iff]
  simp [call, mrec_count_iff]

theorem not_interp_mrec_twoCalls_six : ¬ MayReturn (interp_mrec count (twoCalls (C := C))) 6 := by
  rw [← mayReturnWith_true_iff, interp_mrec_twoCalls_iff]
  simp

/-! ## A choice between two calls returns the result of either call and nothing else -/

/-- Choose a Boolean, then call on `1` or on `2`. -/
def chooseCall : CallTree (fun _ : Unit => Bool) Nat :=
  CTree.tau () fun b => if b then call 1 else call 2

theorem interp_mrec_chooseCall_iff (r : Nat) :
    MayReturnWith answers (interp_mrec count chooseCall) r ↔ r = 1 ∨ r = 2 := by
  simp [chooseCall, call, mrec_count_iff, eq_comm, or_comm]

theorem not_interp_mrec_chooseCall_three :
    ¬ MayReturnWith answers (interp_mrec count chooseCall) 3 := by
  rw [interp_mrec_chooseCall_iff]
  simp

/-! ## `grind` reduces `interp_mrec` on a tree without calls by the tag of `interp_mrec_iff` -/

example (v r : Nat) :
    MayReturnWith answers (interp_mrec count (pure v : CallTree C Nat)) r ↔ r = v := by
  grind

example (v r : Nat) : MayReturn (interp_mrec count (pure v : CallTree C Nat)) r ↔ r = v := by
  grind

/-! ## A handler that calls itself forever returns nothing: divergence is not a result -/

-- With no result assumed for a call, `forever` has no result under any answer restriction.
theorem not_mrec_forever (n r : Nat) : ¬ MayReturnWith answers (mrec (forever (C := C)) n) r := by
  intro h
  have hcall := h.mrec_induction (fun _ _ => False)
  simp [forever, call] at hcall

theorem not_interp_mrec_forever_call (r : Nat) :
    ¬ MayReturnWith answers (interp_mrec forever (call (C := C) 0)) r := by
  intro h
  have hcall := h.interp_mrec_induction (fun _ _ => False) (by simp [forever, call])
  simp [call] at hcall

/-! ## A callee that fails at some depth returns nothing -/

theorem not_mrec_failAt (n r : Nat) : ¬ MayReturn (mrec (failAt (C := C)) n) r := by
  induction n generalizing r <;> rw [MayReturn.mrec_iff] <;> simp_all [failAt, call]

-- The failure is two calls deep: `failAt 2` calls `1`, which calls `0`, which fails.
example : failAt (C := C) 2 = call 1 ∧ failAt (C := C) 1 = call 0 ∧ failAt (C := C) 0 = fail := by
  simp [failAt]

/-! ## An effect that the handler passes on is answered as the answer restriction permits -/

theorem mrec_asker_iff (n r : Nat) : MayReturn (mrec (asker (C := C)) n) r ↔ r = 1 ∨ r = 2 := by
  rw [MayReturn.mrec_iff]
  simp [asker, Bind.bind, or_comm]

theorem mrec_asker_onlyTrue_iff (n r : Nat) :
    MayReturnWith OnlyTrue (mrec (asker (C := C)) n) r ↔ r = 1 := by
  rw [MayReturnWith.mrec_iff]
  simp [asker, Bind.bind, OnlyTrue]

theorem interp_mrec_asker_iff (r : Nat) :
    MayReturn (interp_mrec asker (call (C := C) 0)) r ↔ r = 1 ∨ r = 2 := by
  simp [call, mrec_asker_iff]

theorem not_interp_mrec_asker_onlyTrue_two :
    ¬ MayReturnWith OnlyTrue (interp_mrec asker (call (C := C) 0)) 2 := by
  simp [call, mrec_asker_onlyTrue_iff]

/-! ## Mutual recursion through one `mrec` returns exactly the right Boolean -/

/-- `ParityE` has two calls: `.inl n` asks whether `n` is even and `.inr n` whether `n` is odd. -/
abbrev ParityE : Nat ⊕ Nat → Type := fun _ => Bool

/-- Each parity question on `n + 1` calls the other question on `n`. -/
def parity : (i : Nat ⊕ Nat) → CTree (ParityE ⊕ₑ (ErrorE ⊕ₑ UBE)) C (ParityE i)
  | .inl n => if n = 0 then pure true else CTree.trigger (SubE := ParityE) (.inr (n - 1))
  | .inr n => if n = 0 then pure false else CTree.trigger (SubE := ParityE) (.inl (n - 1))

theorem mrec_parity_iff (n : Nat) (b : Bool) :
    (MayReturn (mrec (parity (C := C)) (.inl n)) b ↔ b = decide (n % 2 = 0)) ∧
      (MayReturn (mrec (parity (C := C)) (.inr n)) b ↔ b = decide (n % 2 = 1)) := by
  have hmod (m : Nat) : ((m + 1) % 2 = 0 ↔ m % 2 = 1) ∧ ((m + 1) % 2 = 1 ↔ m % 2 = 0) := by omega
  induction n generalizing b <;> rw [MayReturn.mrec_iff, MayReturn.mrec_iff] <;>
    cases b <;> simp_all [parity]

theorem not_mrec_parity_even_three : ¬ MayReturn (mrec (parity (C := C)) (.inl 3)) true := by
  simp [mrec_parity_iff]

end MayReturnTest
