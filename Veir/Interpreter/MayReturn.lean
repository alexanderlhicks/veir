module

public import Veir.Interpreter.CTree

import all Veir.Interpreter.CTree

/-!
# The values a CTree can return under restricted answers

`CTree.MayReturnWith answers t r` generalizes `CTree.MayReturn`. On the path that returns `r`, each
visible effect `e` of `t` is answered only by a value `a` with `answers e a`. With every answer
permitted it is `MayReturn` (`CTree.mayReturnWith_true_iff`).
-/

open CTree

public section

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

end CTree

end Veir

end
