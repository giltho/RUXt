import RUXt.Semantics.Summary.Derive
import RUXt.Examples.RISL

/-!
# Deriving the postcondition of a merged call in RISL

The specification context holding the specification of a called function
(`SpecCtx.fromPicks`) and the instance of the RISL `call` rule deriving the merged call of
picked summaries (`wfSpec_mergeCall`).  The type arguments and input values of the call are
given both as well-sized tuples (`Picks.callTyArgs`, `Picks.callValArgs`) and as lists
(`Picks.callTys`, `Picks.callVals`), over the telescope of the derived triple
(`Picks.derivedTele`).
-/

namespace RUXt

namespace Picks

/-- The telescope of the triple derived for a call on the picked summaries: the symbolic
values, input values and results of the call, followed by the types supplied for the `arity`
type parameters of the called function and for the free type parameters of the picked
summaries (`Picks.callTele`), lifted, and by the subvariant arguments supplied for the input
values of the picked summaries. -/
abbrev derivedTele (ςs : Picks) (arity : ℕ) : Tele.{1} :=
  polyTele ςs.valArity (ςs.callTele arity)

/-- The type arguments of the merged call, read off the telescope of the derived triple as a
*well-sized* tuple: exactly the `arity` type parameters of the called function, taken from the
types the call is made at. -/
def callTyArgs (ςs : Picks) (arity : ℕ) : TeleArg (ςs.derivedTele arity) → TyArgs arity :=
  fun args => (args.fst.ulower.snd.splitUniform arity ςs.freeArity).1

/-- The input values of the merged call, read off the telescope of the derived triple as a
*well-sized* tuple: exactly one value per picked summary. -/
def callValArgs (ςs : Picks) (arity : ℕ) :
    TeleArg (ςs.derivedTele arity) → ValArgs ςs.length :=
  fun args => TeleArg.ofListPad .unit ςs.length (ςs.mergeVals args.snd args.fst.ulower.fst)

/-- The type arguments of the merged call, as the list a call expression carries. -/
def callTys (ςs : Picks) (arity : ℕ) : TeleArg (ςs.derivedTele arity) → List Ty :=
  fun args => (ςs.callTyArgs arity args).toList

/-- The input values of the merged call, as the list a call expression carries. -/
def callVals (ςs : Picks) (arity : ℕ) : TeleArg (ςs.derivedTele arity) → List Val :=
  fun args => (ςs.callValArgs arity args).toList

@[simp] theorem callTys_apply (ςs : Picks) (arity : ℕ)
    (args : TeleArg (ςs.derivedTele arity)) :
    ςs.callTys arity args = ςs.mergeTys args.fst.ulower := by
  rw [callTys, callTyArgs, mergeTys, TyArgs.tyParams]

@[simp] theorem callVals_apply (ςs : Picks) (arity : ℕ)
    (args : TeleArg (ςs.derivedTele arity)) :
    ςs.callVals arity args = ςs.mergeVals args.snd args.fst.ulower.fst := by
  rw [callVals, callValArgs, TeleArg.toList_ofListPad _
    (ςs.mergeVals_length args.snd args.fst.ulower.fst)]

/-- The program of the derived triple is the merged call, written with its type and value
projections. -/
theorem mergeCall_expr (ςs : Picks) (f : Fid) {arity : ℕ} :
    ςs.mergeCall f = SymExpr.call f (ςs.callTys arity) (ςs.callVals arity) :=
  funext fun args => by
    show Expr.call f (TyArgs.tyParams args.fst.ulower.snd)
        (Term.ofVals (ςs.merge [] (fun _ r _ _ _ rs => r :: rs) args.snd
          args.fst.ulower.fst)) = _
    rw [SymExpr.call_apply, callTys_apply, callVals_apply, mergeTys, mergeVals]

end Picks

/-- The specification context holding the specification of the function being executed:
its precondition is the resources the picked summaries own, and it is called at the first
`arity` type parameters of the derived source — those of the called function — on their
results.  The specification is added to the context `Γ`. -/
abbrev SpecCtx.fromPicks (ςs : Picks) (f : Fid) (arity : ℕ) (ε : LExit)
    (Ψ : ςs.DerivedPost arity) (Γ : SpecCtx.{0} := ∅) : SpecCtx.{0} :=
  SpecCtx.update ⟨_, ςs.callTys arity, ςs.callVals arity, ςs.mergeOwned, ε, Ψ⟩ f Γ

/-- The `call` rule of RISL, applied to the merged call of the picked summaries. -/
theorem wfSpec_mergeCall {Γ : SpecCtx.{0}} (ςs : Picks) (f : Fid) (arity : ℕ)
    (ε : LExit) (Ψ : ςs.DerivedPost arity)
    (hmem : (⟨_, ςs.callTys arity, ςs.callVals arity,
      ςs.mergeOwned, ε, Ψ⟩ : FunSpec.{0}) ∈ Γ f) :
    WfSpec Γ ⟨ςs.mergeOwned, ςs.mergeCall f, ε, Ψ⟩ := by
  rw [Picks.mergeCall_expr]
  exact .call hmem

end RUXt
