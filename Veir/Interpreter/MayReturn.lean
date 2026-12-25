module

public import Veir.Interpreter.CTree
public import CTree.Rel

import all Veir.Interpreter.CTree
import all CTree.Iter
import all CTree.Interp

/-!
# The values a CTree can return through loops and handlers

`CTree.MayReturnWith answers t r` generalizes `CTree.MayReturn`. On the path that returns `r`, each
visible effect `e` of `t` is answered only by a value `a` with `answers e a`. With every answer
permitted it is `MayReturn` (`CTree.mayReturnWith_true_iff`).

For `CTree.iter` the file gives a one-step unfolding (`iter_iff`), a characterization by finite
chains of loop steps (`iter_iff_star`) and an invariant principle (`iter_induction`).
`interp_iff` states the results of `CTree.interp h t`. They are the results of `t` with each effect
`e` answered by a value that `h e` may return. Each of these is stated for `MayReturnWith` and for
`MayReturn`.

`CTree.interp_mrec h` and `CTree.mrec h` answer each call `.inl i` by the handler `h i`, which may
call again. `CTree.SumAnswers` joins an answer predicate for the calls and one for the remaining
effects `.inr e`. `interp_mrec_iff` and `mrec_iff` state the results with each call answered by a
result of `mrec h i`, for `MayReturnWith` and for `MayReturn`. `interp_mrec_bind_iff` splits a run
at a `bind`. A call that only calls itself satisfies `mrec_iff` with every set of results. The
invariant principles `interp_mrec_induction` and `mrec_induction` show that such a call returns
nothing. `MayReturnWith.mono` permits more answers.
-/

open CTree

public section

/-! # Answers of a subeffect -/

namespace CTree.Subeffect

@[simp]
theorem exists_map_snd_eq {ι₁ ι₂} {ε₁ : ι₁ → Type u} {ε₂ : ι₂ → Type v} [ε₁ -< ε₂] (i₁ : ι₁)
    (r : ε₁ i₁) : ∃ x, (map (ε₂ := ε₂) i₁).snd x = r :=
  map_surj i₁ r

end CTree.Subeffect

namespace Veir

/-! # Results under restricted answers -/

/--
`CTree.MayReturnWith answers t r` holds when `t` can return `r` along some finite path through its
choices. Each visible effect `e` on this path is answered by a value `a` with `answers e a`.
-/
inductive CTree.MayReturnWith {EIn CIn R : Type} {E : EIn → Type} {C : CIn → Type}
    (answers : (e : EIn) → E e → Prop) : CTree E C R → R → Prop where
  /-- The tree `ret r` returns `r`. -/
  | ret (r : R) : MayReturnWith answers (CTree.ret r) r
  /-- A choice returns what one of its branches returns. -/
  | tau (c : C01In ⊕ CIn) k : ∀ x {r : R}, MayReturnWith answers (k x) r →
      MayReturnWith answers (CTree.tauG c k) r
  /-- A visible effect returns what its continuation returns on one of the permitted answers. -/
  | vis (e : EIn) (k : E e → CTree E C R) (x : E e) {r : R} :
      answers e x → MayReturnWith answers (k x) r → MayReturnWith answers (CTree.vis e k) r

namespace CTree

variable {EIn CIn R : Type} {E : EIn → Type} {C : CIn → Type}

namespace MayReturnWith

variable {answers : (e : EIn) → E e → Prop}

/-! ## Constructor equations -/

@[simp, grind =]
theorem pure_iff (v r : R) : MayReturnWith answers (pure v : CTree E C R) r ↔ r = v := by
  constructor
  · intro h
    generalize heq : (pure v : CTree E C R) = t at h
    cases h <;> have hhead := congrArg CTree.unfold heq <;>
      simp only [unfold_pure, unfold_ret, unfold_tauG, unfold_vis] at hhead <;> cases hhead <;>
      grind
  · rintro rfl
    exact .ret _

@[simp, grind =]
theorem tauG_iff (c : C01In ⊕ CIn) (k : (C01 ⊕ₑ C) c → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.tauG c k) r ↔ ∃ x, MayReturnWith answers (k x) r := by
  constructor
  · intro h
    generalize heq : CTree.tauG c k = t at h
    cases h <;> have hhead := congrArg CTree.unfold heq <;>
      simp only [unfold_ret, unfold_tauG, unfold_vis] at hhead <;> cases hhead <;> grind
  · grind [tau c k]

@[simp, grind =]
theorem tau_iff (c : CIn) (k : C c → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.tau c k) r ↔ ∃ x, MayReturnWith answers (k x) r := by
  simp [CTree.tau_def]

@[simp, grind =]
theorem tau1_iff (t : CTree E C R) (r : R) :
    MayReturnWith answers (CTree.tau1 t) r ↔ MayReturnWith answers t r := by
  simp only [CTree.tau1_def, tauG_iff]
  simp [C01]

@[simp, grind =]
theorem vis_iff (e : EIn) (k : E e → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.vis e k) r ↔ ∃ x, answers e x ∧ MayReturnWith answers (k x) r := by
  constructor
  · intro h
    generalize heq : CTree.vis e k = t at h
    cases h <;> have hhead := congrArg CTree.unfold heq <;>
      simp only [unfold_ret, unfold_tauG, unfold_vis] at hhead <;> cases hhead <;> grind
  · grind [vis e k]

@[simp, grind =]
theorem bind_iff {X : Type} (t : CTree E C X) (k : X → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.bind t k) r ↔
      ∃ x, MayReturnWith answers t x ∧ MayReturnWith answers (k x) r := by
  constructor
  · intro h
    generalize heq : CTree.bind t k = tk at h
    induction h generalizing t <;> cases t with
    | ret x => grind [ret]
    | tau | vis =>
      have hhead := congrArg CTree.unfold heq
      simp only [CTree.CTree.bind_tau, CTree.CTree.bind_vis, unfold_ret, unfold_tauG,
        unfold_vis] at hhead
      cases hhead <;> grind
  · rintro ⟨x, ht, hk⟩
    induction ht <;> grind

@[simp, grind =]
theorem trigger_iff {SubEIn : Type} {SubE : SubEIn → Type} [SubE -< E] (e : SubEIn)
    (r : SubE e) :
    MayReturnWith answers (CTree.trigger (E := E) (C := C) e) r ↔
      ∃ x, answers (Subeffect.mapEff SubE E e) x ∧ Subeffect.mapCont SubE E e x = r := by
  simp [CTree.trigger_def, eq_comm]

@[simp, grind =]
theorem fail_iff [ErrorE -< E] (r : R) :
    MayReturnWith answers (fail : CTree E C R) r ↔ False := by
  simp only [fail, Bind.bind, iff_false, ErrorE]
  grind

@[simp, grind =]
theorem ub_iff [UBE -< E] (r : R) : MayReturnWith answers (ub : CTree E C R) r ↔ False := by
  simp only [ub, Bind.bind, iff_false, UBE]
  grind

end MayReturnWith

/-! ## Every answer permitted -/

/-- With every answer permitted, `MayReturnWith` is `MayReturn`. -/
@[simp, grind =]
theorem mayReturnWith_true_iff (t : CTree E C R) (r : R) :
    MayReturnWith (fun _ _ => True) t r ↔ MayReturn t r := by
  constructor <;> intro h <;> induction h <;> grind

/--
info: 'Veir.CTree.mayReturnWith_true_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mayReturnWith_true_iff

namespace MayReturnWith

variable {answers : (e : EIn) → E e → Prop}

/-! ## Loops -/

/--
This lemma unfolds one step of a loop. `iter body i` returns `r` exactly when `body i` exits with
`r`, or continues with some `j` from which the loop returns `r`.
-/
theorem iter_iff {I : Type} (body : I → CTree E C (I ⊕ R)) (i : I) (r : R) :
    MayReturnWith answers (CTree.iter body i) r ↔
      MayReturnWith answers (body i) (.inr r) ∨
        ∃ j, MayReturnWith answers (body i) (.inl j) ∧
          MayReturnWith answers (CTree.iter body j) r := by
  rw [CTree.iter.eq_1]
  simp [Bind.bind, Sum.exists, or_comm]

/--
info: 'Veir.CTree.MayReturnWith.iter_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms iter_iff

/--
This lemma is the invariant principle for loops. Every result of `iter body i` satisfies `post` if
three conditions hold. First, `inv` holds at `i` (`init`). Second, `inv` holds after each `.inl`
step of `body` from a state in `inv` (`step`). Third, each `.inr` exit of `body` from a state in
`inv` satisfies `post` (`exit`).
-/
theorem iter_induction {I : Type} {body : I → CTree E C (I ⊕ R)} {i : I} {r : R}
    (h : MayReturnWith answers (CTree.iter body i) r) (inv : I → Prop) (post : R → Prop)
    (init : inv i) (step : ∀ a b, inv a → MayReturnWith answers (body a) (.inl b) → inv b)
    (exit : ∀ a v, inv a → MayReturnWith answers (body a) (.inr v) → post v) : post r := by
  -- `K` is the continuation of `iter.eq_1`, kept opaque so that `simp` leaves it alone.
  obtain ⟨K, hinl, hinr, hiter⟩ : ∃ K : I ⊕ R → CTree E C R,
      (∀ j, K (.inl j) = CTree.tau1 (CTree.iter body j)) ∧ (∀ r, K (.inr r) = pure r) ∧
      ∀ j, CTree.iter body j = CTree.bind (body j) K := by
    refine ⟨Sum.elim (fun j => CTree.tau1 (CTree.iter body j)) pure, fun _ => rfl, fun _ => rfl,
      fun j => ?_⟩
    rw [CTree.iter.eq_1]
    simp only [Bind.bind]
    congr 1
    funext x
    cases x <;> rfl
  suffices key : ∀ t r, MayReturnWith answers t r → ∀ s, t = CTree.bind s K →
      (∀ x, MayReturnWith answers s x → Sum.elim inv post x) → post r by
    refine key _ _ h (body i) (hiter i) fun x hx => ?_
    cases x <;> grind
  intro t r h
  induction h with
  | ret => ?_
  | tau _ _ _ _ ih => ?_
  | vis _ _ _ _ _ ih => ?_
  all_goals intro s heq hs; cases s
  case' ret.ret y | tau.ret y | vis.ret y => cases y
  all_goals
    simp only [CTree.bind_pure, hinl, hinr, CTree.tau1_def, CTree.CTree.bind_tau,
      CTree.CTree.bind_vis] at heq
    have hhead := congrArg CTree.unfold heq
    simp only [unfold_ret, unfold_pure, unfold_tauG, unfold_vis] at hhead
    cases hhead
  case ret.ret.inr.refl => simp_all
  case tau.ret.inl.refl =>
    refine ih _ (hiter _) fun z hz => ?_
    have := hs (.inl _) (.ret _)
    cases z <;> grind
  case tau.tau.refl => grind
  case vis.vis.refl => grind

/--
info: 'Veir.CTree.MayReturnWith.iter_induction' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iter_induction

/--
A loop returns `r` exactly when finitely many `.inl` steps of `body` lead from `i` to a state whose
body exits with `r`.
-/
theorem iter_iff_star {I : Type} (body : I → CTree E C (I ⊕ R)) (i : I) (r : R) :
    MayReturnWith answers (CTree.iter body i) r ↔
      ∃ j, Rel.Star (fun a b => MayReturnWith answers (body a) (.inl b)) i j ∧
        MayReturnWith answers (body j) (.inr r) := by
  constructor
  · intro h
    apply h.iter_induction (Rel.Star (fun a b => MayReturnWith answers (body a) (.inl b)) i) <;>
      grind [Rel.Star.trans, Rel.Star.once]
  · rintro ⟨j, hstar, hj⟩
    induction hstar <;> grind [iter_iff]

/--
info: 'Veir.CTree.MayReturnWith.iter_iff_star' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iter_iff_star

/-! ## Handlers -/

/--
`answersF` is an answer predicate on the effects of `h`. `interp h t` returns what `t` returns when
each of its effects `e` is answered by a value that `h e` may return. The results of `interp h t`
and of each `h e` are taken under `answersF`.
-/
@[simp, grind =]
theorem interp_iff {FIn : Type} {F : FIn → Type} {answersF : (f : FIn) → F f → Prop}
    (h : (e : EIn) → CTree F C (E e)) (t : CTree E C R) (r : R) :
    MayReturnWith answersF (CTree.interp h t) r ↔
      MayReturnWith (fun e a => MayReturnWith answersF (h e) a) t r := by
  rw [CTree.interp]
  constructor
  · intro hi
    refine hi.iter_induction
      (fun s => ∀ r', MayReturnWith (fun e a => MayReturnWith answersF (h e) a) s r' →
        MayReturnWith (fun e a => MayReturnWith answersF (h e) a) t r')
      (MayReturnWith (fun e a => MayReturnWith answersF (h e) a) t) (fun _ h => h) ?_ ?_
    · intro s s' hs hstep r' hr'
      cases s <;>
        simp only [unfold_pure, unfold_tauG, unfold_vis, Bind.bind, pure_iff, tauG_iff,
          bind_iff, reduceCtorEq, Sum.inl.injEq] at hstep <;>
        grind
    · intro s r' hs hstep
      cases s <;>
        simp only [unfold_pure, unfold_tauG, unfold_vis, Bind.bind, pure_iff, tauG_iff,
          bind_iff, reduceCtorEq, Sum.inr.injEq, exists_false, and_false] at hstep
      grind [ret]
  · intro ht
    induction ht with
    | ret v =>
      rw [iter_iff]
      left
      simp
    | tau c k x _ ih =>
      rw [iter_iff]
      right
      grind [unfold_tauG]
    | vis e k a ha _ ih =>
      rw [iter_iff]
      right
      simp only [unfold_vis, Bind.bind] at ih ⊢
      grind

/--
info: 'Veir.CTree.MayReturnWith.interp_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_iff

/-! ## Monotonicity in the answers -/

/-- A tree keeps its results when more answers are permitted. -/
theorem mono {answers answers' : (e : EIn) → E e → Prop} {t : CTree E C R} {r : R}
    (hle : ∀ e a, answers e a → answers' e a) (h : MayReturnWith answers t r) :
    MayReturnWith answers' t r := by
  induction h <;> grind

/--
info: 'Veir.CTree.MayReturnWith.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mono

end MayReturnWith

/-! ## Answers of a sum of effects -/

variable {E'In : Type} {E' : E'In → Type}

/--
`SumAnswers answersE answersE'` is an answer predicate on the sum `E ⊕ₑ E'`. It permits
`answersE` on the effects of `E` and `answersE'` on the effects of `E'`.
-/
@[expose]
def SumAnswers (answersE : (i : EIn) → E i → Prop) (answersE' : (e : E'In) → E' e → Prop) :
    (e : EIn ⊕ E'In) → (E ⊕ₑ E') e → Prop
  | .inl i, a => answersE i a
  | .inr e, a => answersE' e a

@[simp, grind =]
theorem sumAnswers_inl (answersE : (i : EIn) → E i → Prop) (answersE' : (e : E'In) → E' e → Prop)
    (i : EIn) (a : E i) : SumAnswers answersE answersE' (.inl i) a ↔ answersE i a := by
  simp [SumAnswers]

@[simp, grind =]
theorem sumAnswers_inr (answersE : (i : EIn) → E i → Prop) (answersE' : (e : E'In) → E' e → Prop)
    (e : E'In) (a : E' e) : SumAnswers answersE answersE' (.inr e) a ↔ answersE' e a := by
  simp [SumAnswers]

namespace MayReturnWith

variable {answers : (e : E'In) → E' e → Prop}

/-! ## Recursive handlers -/

private theorem interp_mrec_pure_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (v r : R) :
    MayReturnWith answers (CTree.interp_mrec h (pure v)) r ↔ r = v := by
  rw [CTree.interp_mrec, iter_iff]
  simp

private theorem interp_mrec_tauG_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) {c}
    (k : _ → CTree (E ⊕ₑ E') C R) (r : R) :
    MayReturnWith answers (CTree.interp_mrec h (CTree.tauG c k)) r ↔
      ∃ x, MayReturnWith answers (CTree.interp_mrec h (k x)) r := by
  rw [CTree.interp_mrec, iter_iff]
  grind [unfold_tauG]

private theorem interp_mrec_vis_inl_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (i : EIn)
    (k : E i → CTree (E ⊕ₑ E') C R) (r : R) :
    MayReturnWith answers (CTree.interp_mrec h (CTree.vis (.inl i) k)) r ↔
      MayReturnWith answers (CTree.interp_mrec h (CTree.bind (h i) k)) r := by
  rw [CTree.interp_mrec, iter_iff]
  simp [Bind.bind]

private theorem interp_mrec_vis_inr_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (e : E'In)
    (k : E' e → CTree (E ⊕ₑ E') C R) (r : R) :
    MayReturnWith answers (CTree.interp_mrec h (CTree.vis (.inr e) k)) r ↔
      ∃ x, answers e x ∧ MayReturnWith answers (CTree.interp_mrec h (k x)) r := by
  rw [CTree.interp_mrec, iter_iff]
  grind [unfold_vis]

/--
A relation that is closed under the four node rules of the loop of `interp_mrec h` contains every
run of `interp_mrec h t`. A call `.inl i` continues with the tree `h i` bound to the continuation
of the call.
-/
private theorem interp_mrec_node_induction {h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)}
    {t : CTree (E ⊕ₑ E') C R} {r : R} (hrun : MayReturnWith answers (CTree.interp_mrec h t) r)
    (motive : CTree (E ⊕ₑ E') C R → R → Prop) (hpure : ∀ v, motive (pure v) v)
    (htau : ∀ c k x r, motive (k x) r → motive (CTree.tauG c k) r)
    (hcall : ∀ i k r, motive (CTree.bind (h i) k) r → motive (CTree.vis (.inl i) k) r)
    (hvis : ∀ e k x r, answers e x → motive (k x) r → motive (CTree.vis (.inr e) k) r) :
    motive t r := by
  rw [CTree.interp_mrec] at hrun
  refine hrun.iter_induction (fun s => ∀ r, motive s r → motive t r) (motive t) (fun _ h => h)
    ?_ ?_
  · intro s s' hs hstep r' hr'
    cases s with
    | ret v => simp at hstep
    | tau c k =>
      simp only [unfold_tauG, tauG_iff, pure_iff, Sum.inl.injEq] at hstep
      grind [htau c k]
    | vis e k =>
      cases e <;> simp only [unfold_vis, vis_iff, pure_iff, Sum.inl.injEq, Bind.bind] at hstep
      · grind [hcall _ k]
      · grind [hvis _ k]
  · intro s v hs hstep
    cases s with
    | ret v' => grind
    | tau c k => simp at hstep
    | vis e k => cases e <;> simp at hstep

/-- A run of `interp_mrec h` on `s` followed by a run on the continuation is a run on the bind. -/
private theorem interp_mrec_bind {X : Type} {h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)}
    {s : CTree (E ⊕ₑ E') C X} {k : X → CTree (E ⊕ₑ E') C R} {a : X} {r : R}
    (hs : MayReturnWith answers (CTree.interp_mrec h s) a)
    (hk : MayReturnWith answers (CTree.interp_mrec h (k a)) r) :
    MayReturnWith answers (CTree.interp_mrec h (CTree.bind s k)) r := by
  refine hs.interp_mrec_node_induction
    (fun s a => ∀ r, MayReturnWith answers (CTree.interp_mrec h (k a)) r →
      MayReturnWith answers (CTree.interp_mrec h (CTree.bind s k)) r) ?_ ?_ ?_ ?_ r hk
  · simp
  · grind [interp_mrec_tauG_iff]
  · intro i k' r' ih r'' hr''
    have hassoc := CTree.bind_assoc (h i) k' k
    simp only [Bind.bind] at hassoc
    rw [hassoc] at ih
    rw [CTree.CTree.bind_vis, interp_mrec_vis_inl_iff]
    grind
  · grind [interp_mrec_vis_inr_iff]

/--
A result of `t` whose calls are answered by results of `mrec h` is a result of
`interp_mrec h t`.
-/
private theorem interp_mrec_of_sumAnswers {h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)}
    {t : CTree (E ⊕ₑ E') C R} {r : R}
    (ht : MayReturnWith
      (SumAnswers (fun i a => MayReturnWith answers (CTree.mrec h i) a) answers) t r) :
    MayReturnWith answers (CTree.interp_mrec h t) r := by
  induction ht with
  | ret v => simp [interp_mrec_pure_iff]
  | tau c k x _ ih => grind [interp_mrec_tauG_iff]
  | vis e k a ha _ ih =>
    cases e with
    | inl i => grind [interp_mrec_vis_inl_iff, interp_mrec_bind, CTree.mrec]
    | inr e => grind [interp_mrec_vis_inr_iff]

/--
This lemma is the invariant principle for recursive calls. `calls` is a candidate set of results
for each call. Assume that every result of `h i` is in `calls i` when the calls of `h i` are
answered from `calls` (`step`). Then the calls of `t` in a run of `interp_mrec h t` are answered
from `calls`.
-/
theorem interp_mrec_induction {h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)}
    {t : CTree (E ⊕ₑ E') C R} {r : R}
    (hrun : MayReturnWith answers (CTree.interp_mrec h t) r) (calls : (i : EIn) → E i → Prop)
    (step : ∀ i a, MayReturnWith (SumAnswers calls answers) (h i) a → calls i a) :
    MayReturnWith (SumAnswers calls answers) t r := by
  apply hrun.interp_mrec_node_induction (MayReturnWith (SumAnswers calls answers)) <;> grind

/--
info: 'Veir.CTree.MayReturnWith.interp_mrec_induction' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_mrec_induction

/--
`interp_mrec h t` returns what `t` returns under the answer predicate `SumAnswers`. It answers each
call `.inl i` by a result of `mrec h i` and each remaining effect `.inr e` as `answers` permits.
-/
@[simp, grind =]
theorem interp_mrec_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i))
    (t : CTree (E ⊕ₑ E') C R) (r : R) :
    MayReturnWith answers (CTree.interp_mrec h t) r ↔
      MayReturnWith (SumAnswers (fun i a => MayReturnWith answers (CTree.mrec h i) a) answers)
        t r := by
  constructor
  · intro hrun
    apply hrun.interp_mrec_induction
    grind [CTree.mrec, interp_mrec_of_sumAnswers]
  · grind [interp_mrec_of_sumAnswers]

/--
info: 'Veir.CTree.MayReturnWith.interp_mrec_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_mrec_iff

/--
`interp_mrec h` commutes with `bind`: a run on `bind s k` is a run on `s` with some result `a`
followed by a run on `k a`.
-/
theorem interp_mrec_bind_iff {X : Type} (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i))
    (s : CTree (E ⊕ₑ E') C X) (k : X → CTree (E ⊕ₑ E') C R) (r : R) :
    MayReturnWith answers (CTree.interp_mrec h (CTree.bind s k)) r ↔
      ∃ a, MayReturnWith answers (CTree.interp_mrec h s) a ∧
        MayReturnWith answers (CTree.interp_mrec h (k a)) r := by
  simp

/--
info: 'Veir.CTree.MayReturnWith.interp_mrec_bind_iff' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_mrec_bind_iff

/--
`mrec h i` returns what `h i` returns under the answer predicate `SumAnswers`. It answers each call
`.inl j` by a result of `mrec h j` and each remaining effect `.inr e` as `answers` permits. Rewrite
with `rw`, because the right side mentions `mrec h` again and a `simp` rewrite with this lemma
loops.
-/
theorem mrec_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (i : EIn) (a : E i) :
    MayReturnWith answers (CTree.mrec h i) a ↔
      MayReturnWith (SumAnswers (fun j b => MayReturnWith answers (CTree.mrec h j) b) answers)
        (h i) a := by
  rw [CTree.mrec, interp_mrec_iff]

/--
info: 'Veir.CTree.MayReturnWith.mrec_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mrec_iff

/--
This lemma is the invariant principle for `mrec`. Assume that every result of each `h j` is in
`calls j` when the calls of `h j` are answered from `calls` (`step`). Then every result of
`mrec h i` is in `calls i`.
-/
theorem mrec_induction {h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)} {i : EIn} {a : E i}
    (hrun : MayReturnWith answers (CTree.mrec h i) a) (calls : (j : EIn) → E j → Prop)
    (step : ∀ j b, MayReturnWith (SumAnswers calls answers) (h j) b → calls j b) : calls i a := by
  rw [CTree.mrec] at hrun
  grind [hrun.interp_mrec_induction calls step]

/--
info: 'Veir.CTree.MayReturnWith.mrec_induction' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mrec_induction

end MayReturnWith

/-! # Corollaries for `MayReturn` -/

namespace MayReturn

@[simp, grind =]
theorem tau1_iff (t : CTree E C R) (r : R) : MayReturn (CTree.tau1 t) r ↔ MayReturn t r := by
  simp only [← mayReturnWith_true_iff, MayReturnWith.tau1_iff]

/-- A triggered effect may return each of its answers. -/
@[simp, grind =]
theorem trigger_iff {SubEIn : Type} {SubE : SubEIn → Type} [SubE -< E] (e : SubEIn)
    (r : SubE e) : MayReturn (CTree.trigger (E := E) (C := C) e) r ↔ True := by
  simp [← mayReturnWith_true_iff]

/--
info: 'Veir.CTree.MayReturn.trigger_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trigger_iff

/--
This lemma unfolds one step of a loop. `iter body i` returns `r` exactly when `body i` exits with
`r`, or continues with some `j` from which the loop returns `r`.
-/
theorem iter_iff {I : Type} (body : I → CTree E C (I ⊕ R)) (i : I) (r : R) :
    MayReturn (CTree.iter body i) r ↔
      MayReturn (body i) (.inr r) ∨
        ∃ j, MayReturn (body i) (.inl j) ∧ MayReturn (CTree.iter body j) r := by
  simp only [← mayReturnWith_true_iff, MayReturnWith.iter_iff body i r]

/--
info: 'Veir.CTree.MayReturn.iter_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms iter_iff

/--
This lemma is the invariant principle for loops. Every result of `iter body i` satisfies `post` if
three conditions hold. First, `inv` holds at `i` (`init`). Second, `inv` holds after each `.inl`
step of `body` from a state in `inv` (`step`). Third, each `.inr` exit of `body` from a state in
`inv` satisfies `post` (`exit`).
-/
theorem iter_induction {I : Type} {body : I → CTree E C (I ⊕ R)} {i : I} {r : R}
    (h : MayReturn (CTree.iter body i) r) (inv : I → Prop) (post : R → Prop) (init : inv i)
    (step : ∀ a b, inv a → MayReturn (body a) (.inl b) → inv b)
    (exit : ∀ a v, inv a → MayReturn (body a) (.inr v) → post v) : post r := by
  simp only [← mayReturnWith_true_iff] at h step exit
  grind [MayReturnWith.iter_induction h inv post]

/--
info: 'Veir.CTree.MayReturn.iter_induction' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iter_induction

/--
A loop returns `r` exactly when finitely many `.inl` steps of `body` lead from `i` to a state whose
body exits with `r`.
-/
theorem iter_iff_star {I : Type} (body : I → CTree E C (I ⊕ R)) (i : I) (r : R) :
    MayReturn (CTree.iter body i) r ↔
      ∃ j, Rel.Star (fun a b => MayReturn (body a) (.inl b)) i j ∧ MayReturn (body j) (.inr r) := by
  simp only [← mayReturnWith_true_iff, MayReturnWith.iter_iff_star body i r]

/--
info: 'Veir.CTree.MayReturn.iter_iff_star' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iter_iff_star

/--
`interp h t` returns what `t` returns when each of its effects `e` is answered by a value that
`h e` may return.
-/
@[simp, grind =]
theorem interp_iff {FIn : Type} {F : FIn → Type} (h : (e : EIn) → CTree F C (E e))
    (t : CTree E C R) (r : R) :
    MayReturn (CTree.interp h t) r ↔ MayReturnWith (fun e a => MayReturn (h e) a) t r := by
  rw [← mayReturnWith_true_iff, MayReturnWith.interp_iff]
  simp only [mayReturnWith_true_iff]

/--
info: 'Veir.CTree.MayReturn.interp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms interp_iff

/-- Lifting the effects of a tree into a larger family keeps its results. -/
theorem interp_trigger_iff {FIn : Type} {F : FIn → Type} [E -< F] (t : CTree E C R) (r : R) :
    MayReturn (CTree.interp (F := F) CTree.trigger t) r ↔ MayReturn t r := by
  rw [interp_iff]
  simp only [trigger_iff, mayReturnWith_true_iff]

/--
info: 'Veir.CTree.MayReturn.interp_trigger_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_trigger_iff

/-! ## Recursive handlers -/

/--
`interp_mrec h t` returns what `t` returns when each call `.inl i` is answered by a result of
`mrec h i`.
-/
@[simp, grind =]
theorem interp_mrec_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (t : CTree (E ⊕ₑ E') C R)
    (r : R) :
    MayReturn (CTree.interp_mrec h t) r ↔
      MayReturnWith (SumAnswers (fun i a => MayReturn (CTree.mrec h i) a) fun _ _ => True)
        t r := by
  simp only [← mayReturnWith_true_iff, MayReturnWith.interp_mrec_iff]

/--
info: 'Veir.CTree.MayReturn.interp_mrec_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_mrec_iff

/--
`mrec h i` returns what `h i` returns when each call `.inl j` is answered by a result of
`mrec h j`. Rewrite with `rw`, because the right side mentions `mrec h` again and a `simp`
rewrite with this lemma loops.
-/
theorem mrec_iff (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (i : EIn) (a : E i) :
    MayReturn (CTree.mrec h i) a ↔
      MayReturnWith (SumAnswers (fun j b => MayReturn (CTree.mrec h j) b) fun _ _ => True)
        (h i) a := by
  simp only [← mayReturnWith_true_iff, MayReturnWith.mrec_iff h i a]

/--
info: 'Veir.CTree.MayReturn.mrec_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mrec_iff

end MayReturn

end CTree

end Veir

end
