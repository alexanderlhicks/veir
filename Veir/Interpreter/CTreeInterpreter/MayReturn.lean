module

public import Veir.Interpreter.CTreeInterpreter
public import Veir.Interpreter.MayReturn

import all Veir.Interpreter.CTreeInterpreter

/-!
# The values the region and call interpreters can return

`interpretRegion` runs the nested regions of a region with `CTree.mrec`. `resolveCalls` runs the
callees of a tree with `CTree.interp_mrec`. This file states their results with
`CTree.MayReturnWith`. `interpretRegion_iff` answers each nested region by a result of
`interpretRegion` on it. `resolveCalls_iff` answers each call by a result of `resolveCalls` on the
body of its callee.
-/

open CTree

public section

namespace Veir.CTree.MayReturnWith

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E] {answers : (e : EIn) → E e → Prop}

/--
`interpretRegion` returns what `interpretCFG` returns on the same region under the answer
predicate `SumAnswers`. It answers each nested region by a result of `interpretRegion` on that
region, its values and its state. Rewrite with `rw`, because the right side mentions
`interpretRegion` again and a `simp` rewrite with this lemma loops.
-/
theorem interpretRegion_iff (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw) (r : InterpreterState ctx × Array RuntimeValue) :
    MayReturnWith answers (interpretRegion interpOpCode region values state inBounds) r ↔
      MayReturnWith
        (SumAnswers (fun run a => MayReturnWith answers
          (interpretRegion interpOpCode run.region run.values run.state run.regionInBounds) a)
          answers)
        (interpretCFG interpOpCode region values state inBounds) r := by
  rw [interpretRegion, mrec_iff]
  simp only [interpretRegion]

/--
info: 'Veir.CTree.MayReturnWith.interpretRegion_iff' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretRegion_iff

/--
`resolveCalls` returns what `tree` returns when each call is answered by a result of
`resolveCalls` on the body of its callee. The callee is the function that `functions` maps the
symbol of the call to, and it must be in bounds. A call to a symbol that `functions` does not
map, or to a function that is out of bounds, has no answer. Rewrite with `rw`, because the right
side mentions `resolveCalls` again and a `simp` rewrite with this lemma loops.
-/
theorem resolveCalls_iff [UBE -< E] (interpOpCode : OpCodeInterpreter (CallE ⊕ₑ E))
    (functions : FunctionMap) {ctx : WfIRContext OpCode} {α : Type}
    (tree : CTree (CallE ⊕ₑ E) FreezeC α) (r : α) :
    MayReturnWith answers (resolveCalls interpOpCode functions (ctx := ctx) tree) r ↔
      MayReturnWith
        (SumAnswers (fun call a => ∃ funcPtr, functions[call.callee]? = some funcPtr ∧
          ∃ inBounds : funcPtr.InBounds ctx.raw, MayReturnWith answers
            (resolveCalls interpOpCode functions (ctx := ctx)
              (interpretFunction interpOpCode funcPtr call.arguments call.memory inBounds)) a)
          answers)
        tree r := by
  rw [resolveCalls, interp_mrec_iff]
  constructor <;> refine mono fun e a => ?_ <;> rcases e with ⟨callee, arguments, memory⟩ | e <;>
    simp only [sumAnswers_inl, sumAnswers_inr, imp_self]
  all_goals
    rw [mrec_iff]
    simp only [resolveCalls, interp_mrec_iff]
    cases functions[callee]? with
    | none => simp
    | some funcPtr => by_cases hin : funcPtr.InBounds ctx.raw <;> simp [hin]

/--
info: 'Veir.CTree.MayReturnWith.resolveCalls_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms resolveCalls_iff

end Veir.CTree.MayReturnWith

end
