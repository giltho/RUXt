import RUXt.Model.Summary.Specialise
import RUXt.Semantics.Summary.Subvariant.Basic

/-!
# The semantics of the specialisation of a subvariant

The reading of a specialised subvariant (`Subvariant.specialise_at`): the subvariant it
specialises, at the input values it keeps with the values the let-bound sources produce woven
in, and at the subvariant arguments it keeps with the postconditions of the supplied summaries
woven in.
-/

namespace RUXt

/-- The body of a specialised subvariant (`Subvariant.specialise`), read at a result value
`r`, a tuple of general arguments and a tuple of subvariant arguments of the specialised
subvariant, *and* at a list `rs` of values the let-bound sources are taken to produce: the
postcondition `Φ` at the input values it keeps with `rs` woven in at the pinned parameters
(`weave`), and at the subvariant arguments it keeps with the postconditions of `ςs` woven in at
the pinned parameters. -/
def Subvariant.specialiseAt (Φ : Subvariant) (ps : List (PVar × TyConsId)) (i : TyIdx)
    (ςs : List Summary) (r : Val)
    (args : TeleArg (Φ.specialise ps i ςs).genTele)
    (S : SubvArgs.{0} (Φ.specialise ps i ςs).valArity) (rs : List Val) : Asrt.{0} :=
  let ⟨kept, vals⟩ := args.snd.splitUniform (Φ.valArity - ςs.length) _
  let ⟨keptSubvs, subvs⟩ := S.splitUniform (Φ.valArity - ςs.length) _
  let ownVals : TeleArg (.uniform Val Φ.valArity) :=
    .ofListPad .unit Φ.valArity (weave .unit i kept.toList rs ps)
  let ownSubvs : SubvArgs Φ.valArity :=
    let pinnedSubvs := ownAssertions ςs args.fst.snd vals subvs
    .ofListPad default Φ.valArity (weave default i keptSubvs.toList pinnedSubvs ps)
  (Φ.asrt r).at (args.fst.fst.app ownVals) ownSubvs

/-- A specialised subvariant (`Subvariant.specialise`), read at a result value, a tuple of
general arguments and a tuple of subvariant arguments: for some list `rs` of values the
let-bound sources produce, the reading `Subvariant.specialiseAt`. -/
theorem Subvariant.specialise_at (Φ : Subvariant) (ps : List (PVar × TyConsId)) (i : TyIdx)
    (ςs : List Summary) (r : Val)
    (args : TeleArg (Φ.specialise ps i ςs).genTele)
    (S : SubvArgs.{0} (Φ.specialise ps i ςs).valArity) :
    ((Φ.specialise ps i ςs).asrt r).at args S
      = .ex fun rs : List Val => Φ.specialiseAt ps i ςs r args S rs := by
  dsimp only [Subvariant.specialise]
  exact polyAsrt_at _ args S

end RUXt
