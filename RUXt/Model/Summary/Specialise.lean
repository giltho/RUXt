import RUXt.Model.Summary.Basic

/-!
# Specialising a summary

Pinning a type parameter of a summary to a type constructor `τ`, described by supplied
summaries — one per parameter carrying the pinned type parameter, in order.  The source is
specialised by let-binding the supplied sources at those parameters (`Source.specialise`), and
the postcondition by instantiating the subvariant arguments of the pinned parameters with the
postconditions of the supplied summaries (`Subvariant.specialise`).

The input values of a specialised summary, and its subvariant arguments alike, come in two
blocks: those kept and those of the supplied sources.

The type parameters of a specialised summary come in four blocks: those kept before the pinned
one, those of `τ`, those kept after the pinned one, and the free ones of the supplied sources.
-/

namespace RUXt

/-! ## Specialising a source -/

/-- The parameters of `s` split by pinning its type parameter `i` to `τ`: those carrying `i`,
now carrying `τ` placed at position `i` (`TyConsId.shiftTo`), and the remaining ones, with their
type constructors specialised (`TyConsId.specSubst`). -/
def Source.pinnedParams (s : Source) (i : TyIdx) (τ : TyConsId) :
    List (PVar × TyConsId) × List (PVar × TyConsId) :=
  s.fn.params.partition (fun ⟨_, τ₀⟩ => τ₀ == .param i)
    |>.map (List.map fun ⟨x, _⟩ => (x, τ.shiftTo i))
      (List.map fun ⟨x, τ₀⟩ => (x, τ₀.substCons (τ.specSubst i)))

/-- The source `s` with its type parameter `i` pinned to the type constructor `τ` (in anonymous
form), the sources of the summaries `ςs` being let-bound at the parameters carrying `i`, in
order.  Its symbolic values are those of `s` followed by those of the supplied sources. -/
def Source.specialise (m : ℕ) (s : Source)
    (i : TyIdx) (τ : TyConsId) (ςs : List Summary) : Source where
  teleOf := s.teleOf.app (mergedTeleOf srcs)
  arity := s.arity - 1 + τ.arity + mergedFreeArity srcs
  fn :=
    -- Split the parameters of `s` into the pinned and the kept ones
    let ⟨pinned, kept⟩ := s.pinnedParams i τ
    let arity := s.arity - 1 + τ.arity
    -- The parameters are the kept ones followed by those of the supplied sources
    { params := kept ++ boundParams m (.replicate ςs.length (τ.shiftTo i)) arity srcs
      -- The result type constructor is that of `s`, specialised
      ty := s.fn.ty.substCons (τ.specSubst i)
      safe := true
      body := fun args types =>
        -- Cut out the type arguments of `τ` and the free ones
        let ⟨τs, free⟩ := (types.block .unit i τ.arity, types.block .unit arity _)
        let pinnedBody :=
          let types :=
            -- The type arguments kept before the pinned one
            let before := types.block .unit 0 i
            -- The pinned type: `τ` instantiated at its type arguments
            let pinnedTy := τ.instantiate τs.toList |>.getD .unit
            -- The type arguments kept after the pinned one
            let after := types.block .unit (i + τ.arity) (s.arity - 1 - i)
            before.appendUniform (after.consUniform pinnedTy) |>.reindex .unit id s.arity
          -- Instantiate the body of `s` at the pinned type
          s.fn.body args.fst types
        -- Let-bind the supplied sources to the pinned parameters in front of it
        pinnedBody.bindSources m types pinned srcs free args.snd }
  where srcs := ςs.map (·.src)

/-! ## Specialising a subvariant -/

/-- The postconditions of the summaries `ςs`, each as an assertion on its result value, at
its own symbolic values from `syms`, its own input values from `vals` and its own subvariant
arguments from `subvs`. -/
def ownAssertions : (ςs : List Summary) →
    TeleArg (Source.mergedTeleOf (ςs.map (·.src))) →
    TeleArg (.uniform Val (Source.mergedValArity (ςs.map (·.src)))) →
    SubvArgs.{0} (Source.mergedValArity (ςs.map (·.src))) →
    List (Val → Asrt.{0})
  | [], _, _, _ => []
  | ς :: ςs, syms, vals, subvs =>
      -- Split off the input values of the head summary
      let ⟨vs, vals⟩ := vals.splitUniform ς.src.fn.params.length _
      -- Split off the subvariant arguments of the head summary, alike
      let ⟨svs, subvs⟩ := subvs.splitUniform ς.src.fn.params.length _
      -- The postcondition of the head summary at its own arguments
      let own v :=
        let vals := vs.reindex .unit id ς.valArity
        let subvs := svs.reindex default id ς.valArity
        ς.ownedAt v (syms.fst.app vals) subvs
      own :: ownAssertions ςs syms.snd vals subvs

/-- The arguments of a source with parameters `ps` pinning its type parameter `i`: the next
element of `rs` at a parameter carrying `i`, and the next element of `vs` elsewhere, `d` standing
for a missing one.  Both the input values and the subvariant arguments are woven this way. -/
def weave {α : Type _} (d : α) (i : TyIdx) (vs : List α) (rs : List α) :
    List (PVar × TyConsId) → List α
  | [] => []
  | ⟨_, τ⟩ :: ps =>
    if τ = .param i then rs.headD d :: weave d i vs rs.tail ps
    else vs.headD d :: weave d i vs.tail rs ps

/-- The subvariant `Φ`, of a source with parameters `ps`, with its type parameter `i` pinned,
the parameters carrying it being described by the summaries `ςs`.  The values the let-bound
supplied sources produce are existentially bound. -/
def Subvariant.specialise (Φ : Subvariant) (ps : List (PVar × TyConsId))
    (i : TyIdx) (ςs : List Summary) : Subvariant where
  teleOf := Φ.teleOf.app (Source.mergedTeleOf (ςs.map (·.src)))
  valArity := Φ.valArity - ςs.length + Source.mergedValArity (ςs.map (·.src))
  -- Bind the values `rs` the let-bound sources produce
  asrt r := polyAsrt fun args S => .ex fun rs =>
    -- Split the input values into the kept ones and those of the supplied summaries
    let ⟨keptV, vals⟩ := args.snd.splitUniform (Φ.valArity - ςs.length) _
    -- Split the subvariant arguments alike
    let ⟨keptS, subvs⟩ := S.splitUniform (Φ.valArity - ςs.length) _
    -- Weave `rs` into the kept input values at the pinned parameters
    let ownVals := .ofListPad .unit Φ.valArity (weave .unit i keptV.toList rs ps)
    -- Weave the postconditions of `ςs` into the kept subvariant arguments at the pinned
    -- parameters
    let ownSubvs :=
      let pinnedSubvs := ownAssertions ςs args.fst.snd vals subvs
      .ofListPad default Φ.valArity (weave default i keptS.toList pinnedSubvs ps)
    -- Read `Φ` at its symbolic values, the woven input values and the woven subvariant
    -- arguments
    (Φ.asrt r).at (args.fst.fst.app ownVals) ownSubvs

/-! ## Specialising a summary -/

/-- The summary `ς` with its type parameter `i` pinned to the type constructor `τ`, described
by the summaries `ςs`, one per parameter of its source carrying `i`, in order. -/
def Summary.specialise (ς : Summary)
    (i : TyIdx) (τ : TyConsId) (ςs : List Summary) : Summary :=
  -- Bound the lengths of all names of `ς` and of the supplied summaries
  let m := maxNameLen (ς.src.fn.paramNames ++ ςs.flatMap fun ς => ς.src.fn.paramNames)
  -- Specialise the postcondition and the source alike
  { owned := ς.owned.specialise ς.src.fn.params i ςs
    fn := (ς.src.specialise m i τ ςs).fn }

end RUXt
