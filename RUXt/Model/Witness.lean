import RUXt.Model.Summary.Derive
import RUXt.Model.Summary.Specialise

/-!
# The witness program of a refutation

A family of picks (`TypePicks`) chooses, for every type parameter of a source, a concrete type,
and, for every parameter of the source, a summary of the type space describing the type picked
for the type parameter that parameter carries.

The witness program (`Source.witness`) specialises the source at every type parameter with the
picks made for it (`Source.specialiseTypes`), and runs the result at a model of the query
`Subvariant.symAsrt`, in which each input value is described by the postcondition of the
summary picked for its parameter (`TypePicks.subvArgs`).
-/

namespace RUXt

/-! ## Families of picks -/

/-- A family of picks: the types picked for the type parameters, and the summaries picked for
the parameters.  The summaries picked at the parameters carrying the type parameter `i`
describe the type picked for `i`. -/
structure TypePicks where
  /-- The type picked for each type parameter, in order. -/
  types : List Ty
  /-- The summary picked for each parameter, in order, with the type constructor that parameter
  carries. -/
  summs : Picks

namespace TypePicks

/-- The pick made for the type parameter `i`: the type picked for it, or the unit type beyond
the list, and the summaries picked at the parameters carrying it, in order. -/
def pick (P : TypePicks) (i : TyIdx) : Ty × List Summary :=
  (P.types.getD i Ty.unit, (P.summs.filter (·.1 == .param i)).map Prod.snd)

/-- A family of picks is available in the type space `S` for the source `s`: there is one type
per type parameter of `s` and one summary per parameter of `s`, picked for the type constructor
that parameter carries, and the summaries picked at the parameters carrying a type parameter are
filed in `S` for the type picked for it and have no type parameter. -/
def Safe (P : TypePicks) (S : SummCtx) (s : Source) : Prop :=
  P.types.length = s.arity ∧ P.summs.tyCons = s.fn.paramCons ∧
    ∀ i < s.arity, ∀ ς ∈ (P.pick i).2, S.MemTy (P.pick i).1.consId ς ∧ ς.src.arity = 0

/-- The symbolic values of all picked summaries, in the order of the parameters. -/
abbrev summsTele (P : TypePicks) : Tele.{0} :=
  Source.mergedTeleOf ((P.summs.map Prod.snd).map (·.src))

/-- The symbolic values of the summaries picked for the type parameter `k`. -/
abbrev pickTele (P : TypePicks) (k : TyIdx) : Tele.{0} :=
  Source.mergedTeleOf ((P.pick k).2.map (·.src))

/-! ## Specialising every type parameter -/

/-- The symbolic values of a source with symbolic values `t` specialised at its first `k` type
parameters: those of `t`, then those of the summaries picked for each of these type
parameters, the last one first, associated to the left. -/
def specTele (P : TypePicks) : ℕ → Tele.{0} → Tele.{0}
  | 0, t => t
  | k + 1, t => P.specTele k (t.app (P.pickTele k))

/-- The source `s` specialised at its type parameter `i` to the type picked for it, the
summaries picked for it being let-bound at the parameters carrying `i`. -/
def specStep (P : TypePicks) (m : ℕ) (i : TyIdx) (s : Source) : Source :=
  let ⟨τ, summs⟩ := P.pick i
  s.specialise m i τ.consId summs

/-- The type arity and template of `s` specialised at its first `k` type parameters, the last
one first. -/
def specFoldFn (P : TypePicks) (m : ℕ) :
    (k : ℕ) → (s : Source) → (n : ℕ) × FunTempl (P.specTele k s.teleOf) n
  | 0, s => ⟨s.arity, s.fn⟩
  | i + 1, s => P.specFoldFn m i (P.specStep m i s)

end TypePicks

/-- The symbolic values of the summaries among `ςs` that are picked for parameters carrying the
type parameter `i`, projected out of those of `ςs`. -/
def pinnedArgs (i : TyIdx) : {ςs : Picks} →
    TeleArg (Source.mergedTeleOf ((ςs.map Prod.snd).map (·.src))) →
    TeleArg (Source.mergedTeleOf (((ςs.filter (·.1 == .param i)).map Prod.snd).map (·.src)))
  | [], _ => .unit
  | (τ, _) :: _, a => by
    dsimp only [List.filter]
    exact match τ == .param i with
      | true => a.fst.app (pinnedArgs i a.snd)
      | false => pinnedArgs i a.snd

namespace Source

/-- The symbolic values of `s` followed by those of the summaries picked for its parameters. -/
abbrev typedTele (s : Source) (P : TypePicks) : Tele.{0} :=
  s.teleOf.app P.summsTele

/-- The source `s` specialised at all of its type parameters with the picks `P`, the last one
first. -/
def specialiseTypes (s : Source) (P : TypePicks) : Source :=
  let ⟨arity, fn⟩ := P.specFoldFn (maxNameLen s.fn.paramNames) s.arity s
  ⟨P.specTele s.arity s.teleOf, arity, fn⟩

/-- The symbolic values of `s` and of the picked summaries, regrouped by type parameter as
symbolic values of the fully specialised source. -/
def reindexArgs {s : Source} {P : TypePicks} (args : TeleArg (s.typedTele P)) :
    TeleArg (s.specialiseTypes P).teleOf :=
  show TeleArg (P.specTele s.arity s.teleOf) from
    s.arity.rec (fun _ a => a) (fun i f _ a => f _ (a.app (pinnedArgs i args.snd)))
      s.teleOf args.fst

/-- The witness program of the source `s` at the picks `P` and the symbolic values `args`. -/
def witness (s : Source) (P : TypePicks) (args : TeleArg (s.typedTele P)) : Expr :=
  -- Specialise every type parameter of `s` with its picks
  let src := s.specialiseTypes P
  -- Regroup the symbolic values of the picked summaries by type parameter
  let args := reindexArgs args
  -- Instantiate the specialised source at no type argument and take its body
  match src.fn.instantiate args [] with
  | some γ => γ.body
  | none => .error

end Source

/-! ## The query at the types a family of picks describes -/

namespace TypePicks

/-- The `n` subvariant arguments the picks supply, at the symbolic values `args` of the picked
summaries: each parameter is described by the postcondition of the summary picked for it, at its
own symbolic values, and the arguments beyond the picked summaries are `default`. -/
def subvArgs : (P : TypePicks) → (n : ℕ) → TeleArg P.summsTele → SubvArgs.{0} n
  | _, 0, _ => PUnit.unit
  | ⟨_, []⟩, n, _ => .replicate n default
  | ⟨τs, (_, ς) :: ςs⟩, n + 1, args =>
    let post v :=
      let vals := .replicate ς.valArity .unit
      let subvs := .replicate ς.valArity default
      ς.ownedAt v (args.fst.app vals) subvs
    ⟨post, subvArgs ⟨τs, ςs⟩ n args.snd⟩

end TypePicks

namespace Subvariant

/-- A subvariant as a symbolic assertion of its symbolic values and those of the picked
summaries, instantiated at the subvariant arguments the picks supply (`TypePicks.subvArgs`),
with its result value and input values existentially bound. -/
def symAsrt (Φ : Subvariant) (P : TypePicks) :
    SymAsrt.{0} (symTele (Φ.teleOf.app P.summsTele)) :=
  RUXt.symAsrt fun args => .ex fun r => .ex fun vs =>
    (Φ.asrt r).at (args.fst.app vs) (P.subvArgs Φ.valArity args.snd)

end Subvariant

end RUXt
