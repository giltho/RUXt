import RUXt.Model.Summary.Basic

/-!
# Deriving a summary from a call

The summaries picked for the parameters of a call (`Picks`), the triple of the call on them
(`Picks.mergeOwned`, `Picks.mergeCall`) and its derivability in a logic (`Picks.DerivableCall`),
the source binding the picked sources in front of the call (`FunDecl.callSource`), and the
passage from the derived postcondition to a subvariant (`Picks.DerivedPost.SimplifiesTo`).
-/

namespace RUXt

/-! ## Picked summaries -/

/-- The summaries picked for the parameters of a call, each with the type constructor it is
picked for. -/
abbrev Picks := List (TyConsId × Summary)

/-- The first `arity` type arguments of a tuple of `arity + extra` type arguments. -/
def TyArgs.tyParams {arity extra : ℕ} (types : TyArgs (arity + extra)) : List Ty :=
  (types.splitUniform arity extra).1.toList

namespace Picks

/-- The type constructors the picked summaries are picked for. -/
def tyCons (ςs : Picks) : List TyConsId := ςs.map Prod.fst

/-- The sources of the picked summaries. -/
def srcs (ςs : Picks) : List Source := ςs.map fun ⟨_, ς⟩ => ς.src
/-- All symbolic values of the picked summaries. -/
def teleOf (ςs : Picks) : Tele := Source.mergedTeleOf ςs.srcs
/-- Total number of free type parameters of the picked summaries. -/
def freeArity (ςs : Picks) : ℕ := Source.mergedFreeArity ςs.srcs
/-- Total number of input values of the picked summaries. -/
def valArity : Picks → ℕ := List.foldr (fun ⟨_, ς⟩ => Nat.add ς.valArity) 0
/-- The number of picked summaries: the number of input values of the call. -/
def size : Picks → ℕ := List.length
/-- The telescope of the call on the picked summaries: their symbolic values, their input
values, and their results. -/
def tripleTele (ςs : Picks) : Tele :=
  ςs.teleOf.app (.uniform Val ςs.valArity) |>.app (.uniform Val ςs.size)

/-- The telescope of the triple of the call to a function with `arity` type parameters on the
picked summaries: that of the call (`Picks.tripleTele`), followed by the types of the type
parameters of the function and of the free type parameters of the picked summaries. -/
def callTele (ςs : Picks) (arity : ℕ) : Tele :=
  ςs.tripleTele.app (.uniform Ty (arity + ςs.freeArity))

/-! ## The triple of the call -/

/-- Fold `f` over the picked summaries of a call, at arguments `args` of the telescope of the
call and subvariant arguments `S` for the input values of the picked summaries.  Each summary is
given its result value, its symbolic values, its subvariant arguments and its input values. -/
def merge {X : Type _} (x : X)
    (f : (ς : Summary) → Val → TeleArg ς.src.teleOf → SubvArgs.{0} ς.valArity →
      TeleArg (.uniform Val ς.valArity) → X → X) :
    (ςs : Picks) → SubvArgs.{0} ςs.valArity → TeleArg ςs.tripleTele → X
  | [], _, _ => x
  | ⟨_, ς⟩ :: (ςs : Picks), S, args =>
      -- Take the symbolic values of the head summary
      let syms := args.fst.fst
      -- Split off the input values of the head summary
      let ⟨rs, rets⟩ := args.fst.snd.splitUniform ς.valArity ςs.valArity
      -- Split off the subvariant arguments of the head summary, alike
      let ⟨subvs, S⟩ := S.splitUniform ς.valArity ςs.valArity
      -- Take the last result value for the head summary
      let ⟨vals, ⟨v, ⟨⟩⟩⟩ := args.snd.splitUniform ςs.size 1
      -- Fold over the remaining summaries, then apply `f` to the head summary
      ςs.merge x f S (syms.snd |>.app rets |>.app vals) |> f ς v syms.fst subvs rs

/-- The precondition of the call: the separating conjunction of the postconditions of the
picked summaries, each at its own arguments. -/
def mergeOwned {arity : ℕ} (ςs : Picks) : PolyAsrt ςs.valArity (ςs.callTele arity) :=
  polyAsrt fun args S =>
    (ςs.merge .emp fun ς r vs subvs rs P => ς.ownedAt r (vs.app rs) subvs ∗ P) S args.fst

/-- The program of the call: `f` at the types of its type parameters, on the results of the
picked summaries. -/
def mergeCall {arity : ℕ} (ςs : Picks) (f : Fid) : PolyExpr ςs.valArity (ςs.callTele arity) :=
  polyExpr fun args S => .call f (TyArgs.tyParams args.snd)
    (Term.ofVals (ςs.merge [] (fun _ r _ _ _ rs => r :: rs) S args.fst))

/-- A postcondition of the call on the picked summaries, over the telescope of the call. -/
abbrev DerivedPost (ςs : Picks) (arity : ℕ) : Type 1 :=
  Val → PolyAsrt ςs.valArity (ςs.callTele arity)

/-- The call to `f` on the picked summaries `ςs` has the postcondition `[ε : Ψ]` in the logic
`L`: the triple from `mergeOwned` through `mergeCall` to `Ψ` is derivable. -/
def DerivableCall (ςs : Picks) (L : Logic.{0}) (Λ : Library) (f : Fid)
    {arity : ℕ} (ε : LExit) (Ψ : ςs.DerivedPost arity) : Prop :=
  L.DerivableSpec Λ ⟨ςs.mergeOwned, ςs.mergeCall f, ε, Ψ⟩

end Picks

namespace FunDecl

/-- The summaries `ςs` picked for a call to `φ` are safe in the type space `S`: each is picked
for the type constructor of the corresponding parameter of `φ`, and is filed in `S` for it. -/
def SafePicks (φ : FunDecl) (S : SummCtx) (ςs : Picks) : Prop :=
  ςs.tyCons = φ.template.paramCons ∧ ∀ p ∈ ςs, S.MemTy p.1 p.2

/-! ## The source of the derived summary -/

/-- The source of the summary derived for a call to `f`, declared by `φ`, on the picked
summaries `ςs`: the picked sources let-bound, one per parameter of `φ`, in front of the call to
`f` on those parameters.  Its symbolic values are those of the picked summaries, and its type
parameters those of `φ` followed by the free ones of the picked sources. -/
def callSource (φ : FunDecl) (f : Fid) (ςs : Picks) : Source where
  teleOf := ςs.teleOf
  arity := φ.arity + ςs.freeArity
  fn :=
    -- Bound the lengths of all names of `φ` and of the picked sources
    let m := max (maxNameLen φ.template.paramNames)
      (List.foldr (fun s => max (maxNameLen s.fn.paramNames)) 0 ςs.srcs)
    -- The parameters are those the picked sources contribute, renamed apart
    { params := boundParams m φ.template.paramCons φ.arity ςs.srcs
      -- The result type constructor is that of `φ`
      ty := φ.template.ty
      safe := .true
      body := fun args types =>
        -- Cut out the free type arguments
        let free := types.block .unit φ.arity ςs.freeArity
        -- Call `f` on the parameters of `φ`
        let call := Expr.call f (TyArgs.tyParams types) (Term.ofVars φ.template.paramNames)
        -- Let-bind the picked sources to those parameters in front of the call
        call.bindSources m types φ.template.params ςs.srcs free args }

/-! ## The subvariant of the derived summary -/

/-- The subvariants of the shape of a call to `φ` on the picked summaries `ςs`: over their
symbolic values and input values, with one subvariant argument per input value.  They describe
the source of the call, whose type parameters are those of `φ` followed by the free ones of the
picked summaries. -/
structure Subvariant (φ : FunDecl) (ςs : Picks) : Type 1 where
  /-- The assertion itself, as a function of the result value. -/
  asrt : Val → PolyAsrt.{0} ςs.valArity (ςs.teleOf.app (.uniform Val ςs.valArity))

/-- A subvariant of the shape of a call, as a plain subvariant. -/
@[coe] def Subvariant.toSubvariant {φ : FunDecl} {ςs : Picks} (Ψ' : φ.Subvariant ςs) :
    RUXt.Subvariant := ⟨ςs.teleOf, ςs.valArity, Ψ'.asrt⟩

set_option synthInstance.checkSynthOrder false in
/-- A subvariant of the shape of a call is implicitly a plain subvariant. -/
instance {φ : FunDecl} {ςs : Picks} : Coe (φ.Subvariant ςs) RUXt.Subvariant :=
  ⟨FunDecl.Subvariant.toSubvariant⟩

end FunDecl

/-- The subvariant `Φ` of the derived summary is obtained from the derived postcondition `Ψ`:
the solver `Θ` reports `Φ` as a simplification of `Ψ` with the input values of the call
existentially bound, at every tuple of types the call is made at. -/
def Picks.DerivedPost.SimplifiesTo {φ : FunDecl} {ςs : Picks}
    (Ψ : ςs.DerivedPost φ.arity) (Θ : Solver) (Φ : φ.Subvariant ςs) : Prop :=
  Θ.Simplify
    (tt := polyTele _ (.cons fun _ : Val =>
      (ςs.teleOf.app (.uniform Val ςs.valArity)).app (.uniform Ty (φ.arity + ςs.freeArity))))
    (polyAsrt fun ⟨r, args⟩ S => (Φ.asrt r).at args.fst S)
    (polyAsrt fun ⟨r, args⟩ S => .ex fun vs => (Ψ r).at ((args.fst.app vs).app args.snd) S)

end RUXt
