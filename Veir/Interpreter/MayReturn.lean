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
  | tau (c : C1In ⊕ CIn) k : ∀ x {r : R}, MayReturnWith answers (k x) r →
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
theorem tauG_iff (c : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) c → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.tauG c k) r ↔ ∃ x, MayReturnWith answers (k x) r := by
  constructor
  · intro h
    generalize heq : CTree.tauG c k = t at h
    cases h <;> have hhead := congrArg CTree.unfold heq <;>
      simp only [unfold_ret, unfold_tauG, unfold_vis] at hhead <;> cases hhead <;> grind
  · rintro ⟨x, h⟩
    exact .tau c k x h

@[simp, grind =]
theorem tau_iff (c : CIn) (k : C c → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.tau c k) r ↔ ∃ x, MayReturnWith answers (k x) r := by
  simp only [CTree.tau_def]
  exact tauG_iff (.inr c) k r

@[simp, grind =]
theorem tau1_iff (t : CTree E C R) (r : R) :
    MayReturnWith answers (CTree.tau1 t) r ↔ MayReturnWith answers t r := by
  simp only [CTree.tau1_def, tauG_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨.unit, h⟩⟩

@[simp, grind =]
theorem vis_iff (e : EIn) (k : E e → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.vis e k) r ↔ ∃ x, answers e x ∧ MayReturnWith answers (k x) r := by
  constructor
  · intro h
    generalize heq : CTree.vis e k = t at h
    cases h <;> have hhead := congrArg CTree.unfold heq <;>
      simp only [unfold_ret, unfold_tauG, unfold_vis] at hhead <;> cases hhead <;> grind
  · rintro ⟨x, hx, h⟩
    exact .vis e k x hx h

@[simp, grind =]
theorem bind_iff {X : Type} (t : CTree E C X) (k : X → CTree E C R) (r : R) :
    MayReturnWith answers (CTree.bind t k) r ↔
      ∃ x, MayReturnWith answers t x ∧ MayReturnWith answers (k x) r := by
  constructor
  · intro h
    generalize heq : CTree.bind t k = tk at h
    induction h generalizing t with
    | ret => ?_
    | tau _ _ x hx ih => ?_
    | vis _ _ x ha hx ih => ?_
    all_goals cases t
    case' ret.ret y | tau.ret y | vis.ret y =>
      simp only [CTree.bind_pure] at heq
      refine ⟨y, .ret y, ?_⟩
      rw [heq]
    case ret.ret => exact .ret _
    case tau.ret => exact .tau _ _ x hx
    case vis.ret => exact .vis _ _ x ha hx
    all_goals
      have hhead := congrArg CTree.unfold heq
      simp only [CTree.CTree.bind_tau, CTree.CTree.bind_vis, unfold_ret, unfold_tauG,
        unfold_vis] at hhead
      cases hhead
    case tau.tau.refl => obtain ⟨y, hy, hk⟩ := ih _ rfl; exact ⟨y, .tau _ _ x hy, hk⟩
    case vis.vis.refl => obtain ⟨y, hy, hk⟩ := ih _ rfl; exact ⟨y, .vis _ _ x ha hy, hk⟩
  · rintro ⟨x, ht, hk⟩
    induction ht with
    | ret => simp only [CTree.CTree.bind_ret]; exact hk
    | tau c k' x _ ih => simp only [CTree.CTree.bind_tau]; exact .tau c _ x (ih hk)
    | vis e k' x hx _ ih => simp only [CTree.CTree.bind_vis]; exact .vis e _ x hx (ih hk)

@[simp, grind =]
theorem trigger_iff {SubEIn : Type} {SubE : SubEIn → Type} [SubE -< E] (e : SubEIn)
    (r : SubE e) :
    MayReturnWith answers (CTree.trigger (E := E) (C := C) e) r ↔
      ∃ x, answers (Subeffect.mapEff SubE E e) x ∧ Subeffect.mapCont SubE E e x = r := by
  simp [CTree.trigger_def, eq_comm]

@[simp, grind =]
theorem fail_iff [ErrorE -< E] (r : R) :
    MayReturnWith answers (fail : CTree E C R) r ↔ False := by
  simp only [fail, Bind.bind, bind_iff, iff_false, not_exists, not_and]
  exact fun x _ => nomatch x

@[simp, grind =]
theorem ub_iff [UBE -< E] (r : R) : MayReturnWith answers (ub : CTree E C R) r ↔ False := by
  simp only [ub, Bind.bind, bind_iff, iff_false, not_exists, not_and]
  exact fun x _ => nomatch x

end MayReturnWith

/-- With every answer permitted, `MayReturnWith` is `MayReturn`. -/
@[simp, grind =]
theorem mayReturnWith_true_iff (t : CTree E C R) (r : R) :
    MayReturnWith (fun _ _ => True) t r ↔ MayReturn t r := by
  constructor
  · intro h
    induction h with
    | ret => exact .ret _
    | tau c k x _ ih => exact .tau c k x ih
    | vis e k x _ _ ih => exact .vis e k x ih
  · intro h
    induction h with
    | ret => exact .ret _
    | tau c k x _ ih => exact .tau c k x ih
    | vis e k x _ ih => exact .vis e k x trivial ih

/--
info: 'Veir.CTree.mayReturnWith_true_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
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
Invariant principle for loops. Every result of `iter body i` satisfies `post` if three conditions
hold. First, `inv` holds at `i` (`init`). Second, `inv` holds after each `.inl` step of `body` from
a state in `inv` (`step`). Third, each `.inr` exit of `body` from a state in `inv` satisfies `post`
(`exit`).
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
  | tau _ _ x _ ih => ?_
  | vis _ _ x hans _ ih => ?_
  all_goals intro s heq hs; cases s
  case' ret.ret y | tau.ret y | vis.ret y => cases y
  all_goals
    simp only [CTree.bind_pure, hinl, hinr, CTree.tau1_def, CTree.CTree.bind_tau,
      CTree.CTree.bind_vis] at heq
    have hhead := congrArg CTree.unfold heq
    simp only [unfold_ret, unfold_pure, unfold_tauG, unfold_vis] at hhead
    cases hhead
  case ret.ret.inr.refl => exact hs (.inr _) (.ret _)
  case tau.ret.inl.refl =>
    refine ih _ (hiter _) fun z hz => ?_
    cases z with
    | inl j => exact step _ j (hs (.inl _) (.ret _)) hz
    | inr r => exact exit _ r (hs (.inl _) (.ret _)) hz
  case tau.tau.refl => exact ih _ rfl fun z hz => hs z (.tau _ _ x hz)
  case vis.vis.refl => exact ih _ rfl fun z hz => hs z (.vis _ _ x hans hz)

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
    exact h.iter_induction (Rel.Star _ i)
      (fun r => ∃ j, Rel.Star _ i j ∧ MayReturnWith answers (body j) (.inr r)) (.base i)
      (fun _ _ ha hb => Rel.Star.unfold_r _ ⟨_, ha, hb⟩) (fun j _ hj hr => ⟨j, hj, hr⟩)
  · rintro ⟨j, hstar, hj⟩
    induction hstar with
    | base => exact (iter_iff body _ r).mpr (.inl hj)
    | iter a b c hab _ ih => exact (iter_iff body a r).mpr (.inr ⟨b, hab, ih hj⟩)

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
          bind_iff, reduceCtorEq, Sum.inl.injEq] at hstep
      · obtain ⟨x, rfl⟩ := hstep
        exact hs r' (.tau _ _ x hr')
      · obtain ⟨a, ha, rfl⟩ := hstep
        exact hs r' (.vis _ _ a ha hr')
    · intro s r' hs hstep
      cases s <;>
        simp only [unfold_pure, unfold_tauG, unfold_vis, Bind.bind, pure_iff, tauG_iff,
          bind_iff, reduceCtorEq, Sum.inr.injEq, exists_false, and_false] at hstep
      subst hstep
      exact hs _ (.ret _)
  · intro ht
    induction ht with
    | ret v =>
      rw [iter_iff]
      left
      simp
    | tau c k x _ ih =>
      rw [iter_iff]
      right
      exact ⟨k x, by simp only [unfold_tauG, tauG_iff, pure_iff]; exact ⟨x, rfl⟩, ih⟩
    | vis e k a ha _ ih =>
      rw [iter_iff]
      right
      exact ⟨k a, by simp only [unfold_vis, Bind.bind, bind_iff, pure_iff]; exact ⟨a, ha, rfl⟩, ih⟩

/--
info: 'Veir.CTree.MayReturnWith.interp_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interp_iff

end MayReturnWith

/-! # Corollaries for `MayReturn` -/

namespace MayReturn

@[simp, grind =]
theorem tau1_iff (t : CTree E C R) (r : R) : MayReturn (CTree.tau1 t) r ↔ MayReturn t r := by
  simp only [CTree.tau1_def, tauG_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨.unit, h⟩⟩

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
  simp only [← mayReturnWith_true_iff]
  exact MayReturnWith.iter_iff body i r

/--
info: 'Veir.CTree.MayReturn.iter_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms iter_iff

/--
Invariant principle for loops. Every result of `iter body i` satisfies `post` if three conditions
hold. First, `inv` holds at `i` (`init`). Second, `inv` holds after each `.inl` step of `body` from
a state in `inv` (`step`). Third, each `.inr` exit of `body` from a state in `inv` satisfies `post`
(`exit`).
-/
theorem iter_induction {I : Type} {body : I → CTree E C (I ⊕ R)} {i : I} {r : R}
    (h : MayReturn (CTree.iter body i) r) (inv : I → Prop) (post : R → Prop) (init : inv i)
    (step : ∀ a b, inv a → MayReturn (body a) (.inl b) → inv b)
    (exit : ∀ a v, inv a → MayReturn (body a) (.inr v) → post v) : post r := by
  simp only [← mayReturnWith_true_iff] at h step exit
  exact h.iter_induction inv post init step exit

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
  simp only [← mayReturnWith_true_iff]
  exact MayReturnWith.iter_iff_star body i r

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

end MayReturn

end CTree

end Veir

end
