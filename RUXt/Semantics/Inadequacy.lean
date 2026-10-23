import RUXt.Model.Refute
import RUXt.Semantics.Summary.Derive
import RUXt.Semantics.Summary.Specialise
import RUXt.Semantics.Witness

/-!
# Adequacy of the refutation algorithm

What a refutation claims (`Library.HasRefutedType`, `Library.Inadequate`), examples of the
specialisation rule firing, validity of well-formed type spaces (`summCtx_soundness`), and the
adequacy result `inadequacy`: a refuted type assignment is inadequate.
-/

namespace RUXt

/-! ### What a refutation claims -/

/-- A type assignment in the library can be refuted: the refutation is carried out in some
**sound** program logic `L` (`Logic.Sound`), which is all a refutation is worth. -/
def Library.HasRefutedType (Λ : Library) (e : Expr) : Prop :=
  ∃ L, L.Sound ∧ ∃ S, WfSummCtx L semSolver Λ S ∧ Λ.TryRefute L semSolver S (.inr e)

/-- A main program exhibits undefined behaviour. -/
def Library.Inadequate (Λ : Library) (e : Expr) : Prop :=
  ∃ τ, SafeMain Λ τ e ∧ ∃ h, Λ ⊢ ⟨∅ | e⟩ ⇓ ⟨h | .err⟩

/-! ## Properties

### The specialisation rule can fire

The rule is not vacuous: the identity summary of the base type space can be specialised at
the unit type, described by the summary of unit values, and the resulting summary — an
inhabitant of the unit type constructor — extends the base type space to a well-formed
one.  Nor is it restricted to concrete types: the identity summary can equally be specialised
at a type constructor using a type parameter of its own — the identity constructor, described
by the identity summary itself. -/

/-- The base type space contains the summary of unit values, filed for the unit type
constructor. -/
theorem base_mem_unit :
    SummCtx.base.MemTy (.base .unit) (Summary.base .unit) := by
  simp [SummCtx.base, SummCtx.MemTy, SummCtx.update, Function.update]

/-- The specialisation rule applies to the base type space: the type parameter of the
identity summary may be pinned to the unit type, described by the summary of unit
values. -/
theorem trySpecialise_id_unit :
    SummCtx.base.TrySpecialise .unit
      (Summary.id.specialise 0 .unit [Summary.base .unit]) := by
  refine ⟨Summary.id, ⟨.param 0, SummCtx.mem_update_self _ _ _⟩, 0, Nat.zero_lt_one,
    .unit, [Summary.base .unit], ?_, rfl, rfl, rfl⟩
  intro ς hς
  obtain rfl : ς = Summary.base .unit := by simpa using hς
  exact base_mem_unit

/-- Extending the base type space by that specialisation gives a well-formed type space. -/
theorem wfSummCtx_base_specialise_id_unit (L : Logic.{0}) (Λ : Library) :
    WfSummCtx L semSolver Λ (SummCtx.base.update .unit
      (Summary.id.specialise 0 .unit [Summary.base .unit])) :=
  .specialise .base trySpecialise_id_unit

/-- The specialisation rule applies at a type constructor with type parameters of its own: the
type parameter of the identity summary may be pinned to a type parameter `T` — the identity
constructor, which uses a type parameter — described by the identity summary itself, filed
for that constructor.  The type parameter of the pinned constructor becomes the type
parameter of the specialised summary, which inhabits the identity constructor again. -/
theorem trySpecialise_id_param :
    SummCtx.base.TrySpecialise (.param 0)
      (Summary.id.specialise 0 (.param 0) [Summary.id]) := by
  refine ⟨Summary.id, ⟨.param 0, SummCtx.mem_update_self _ _ _⟩, 0, Nat.zero_lt_one,
    .param 0, [Summary.id], ?_, rfl, by rw [TyConsId.anon_param], rfl⟩
  intro ς hς
  obtain rfl : ς = Summary.id := by simpa using hς
  exact SummCtx.mem_update_self _ _ _

/-- Extending the base type space by that specialisation gives a well-formed type space. -/
theorem wfSummCtx_base_specialise_id_param (L : Logic.{0}) (Λ : Library) :
    WfSummCtx L semSolver Λ (SummCtx.base.update (.param 0)
      (Summary.id.specialise 0 (.param 0) [Summary.id])) :=
  .specialise .base trySpecialise_id_param

/-! ### Every summary of a well-formed type space is in anonymous order

The base summaries are; a summary derived from a call produces the result type constructor of
the called function, which a library orders that way (`Library.tyParamsOrdered`); and pinning a
type parameter preserves the order (`TyConsId.InAnonOrder.substCons_specSubst`). -/

/-- Every summary of the base type space names its type parameters in the order of the
constructor it produces. -/
theorem SummCtx.base_inAnonOrder {τ : TyConsId} {ς : Summary}
    (hin : SummCtx.base.MemTy τ ς) : ς.src.fn.ty.InAnonOrder := by
  simp only [SummCtx.base, List.foldr_cons, List.foldr_nil] at hin
  rcases SummCtx.mem_update hin with ⟨-, rfl⟩ | hin
  · exact (by decide : (TyConsId.param 0).InAnonOrder)
  iterate 4
    rcases SummCtx.mem_update hin with ⟨-, rfl⟩ | hin
    · decide
  exact absurd hin List.not_mem_nil

/-- Every summary derived from a call names its type parameters in the order of the
constructor it produces: that constructor is the result type constructor of the called
function, which the library orders that way. -/
theorem Library.tryRefute_inAnonOrder {Λ : Library} {L : Logic.{0}} {Θ : Solver} {S : SummCtx}
    {τ : TyConsId} {ς : Summary} (h : Λ.TryRefute L Θ S (.inl (τ, ς))) :
    ς.src.fn.ty.InAnonOrder := by
  obtain ⟨f, φ, hmaps, -, ςs, -, -, -, -, -, -, -, -, ⟨-, rfl⟩⟩ := h
  show (φ.callSource f ςs).fn.ty.InAnonOrder
  rw [FunDecl.callSource_ty]
  exact Λ.tyParamsOrdered f φ hmaps

/-- **Every summary of a well-formed type space names its type parameters in the order of the
constructor it produces.** -/
theorem WfSummCtx.inAnonOrder {L : Logic.{0}} {Θ : Solver} {Λ : Library} {S : SummCtx}
    (h : WfSummCtx L Θ Λ S) : ∀ τ ς, S.MemTy τ ς → ς.src.fn.ty.InAnonOrder := by
  induction h with
  | base => exact fun _ _ hin => SummCtx.base_inAnonOrder hin
  | infer _ hrefute ih =>
    intro τ' ς' hin
    rcases SummCtx.mem_update hin with ⟨-, rfl⟩ | hin
    · exact Library.tryRefute_inAnonOrder hrefute
    · exact ih τ' ς' hin
  | specialise _ hspec ih =>
    obtain ⟨ς₀, ⟨C₀, hmem⟩, i, -, τ, ςs, -, -, rfl, rfl⟩ := hspec
    intro τ' ς' hin
    rcases SummCtx.mem_update hin with ⟨-, rfl⟩ | hin
    · exact (ih _ _ hmem).substCons_specSubst i τ.anon
    · exact ih τ' ς' hin

/-! ### Inference soundness -/

/-- Soundness of well-formed type summary contexts, inferred in a sound logic. -/
theorem summCtx_soundness {L : Logic.{0}} (hL : L.Sound) {Λ : Library} {S : SummCtx}
    (hsumm : WfSummCtx L semSolver Λ S) : S.Valid Λ := by
  induction hsumm with
  | base => exact SummCtx.base_valid
  | infer hwf hrefute hctx =>
    obtain ⟨f, φ, hmaps, hsafe, ςs, hpicks,
      ε, Ψ, hcall, Ψ', hequiv, ⟨rfl, ⟨rfl, rfl⟩⟩
    ⟩ := hrefute
    intro τ' ς' hin
    rcases SummCtx.mem_update hin with ⟨hm, rfl⟩ | hin
    · exact ⟨(source_reachable hL hmaps hsafe hctx hwf.inAnonOrder hpicks hcall hequiv).of_match
          hm.symm,
        Source.nonempty_mergedTeleOf (fun s hs => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
          exact (hpicks.valid hctx p.1 p.2 hp).nonempty),
        φ.summary_wellShaped f ςs Ψ'
          (fun p hp => (hpicks.valid hctx p.1 p.2 hp).wellShaped)⟩
    · exact hctx τ' ς' hin
  | specialise hwf hspec hctx =>
    obtain ⟨ς, ⟨C₀, hmem⟩, i, hi, τ, ςs, hςs, hlen, rfl, rfl⟩ := hspec
    have hord : ∀ ς'' ∈ ςs, ς''.src.fn.ty.InAnonOrder :=
      fun ς'' hς'' => hwf.inAnonOrder _ _ (hςs ς'' hς'')
    intro τ' ς' hin
    rcases SummCtx.mem_update hin with ⟨hm, rfl⟩ | hin
    · exact ((Summary.specialise_valid hi (TyConsId.anon_anon τ) (hctx _ _ hmem)
        (fun ς'' hς'' => (hctx _ _ (hςs ς'' hς'')).of_match (TyConsId.match_anon τ)) hord
          (hlen.trans Source.length_specParams.symm)).of_match hm.symm)
    · exact hctx τ' ς' hin

/-! ### Auxiliary lemmas -/

private theorem frame_err_preservation {Λ : Library} {e : Expr} {h h' : Heap} {ε : Exit}
    (hstep : Λ ⊢ ⟨h | e⟩ ⇓ᵢ ⟨h' | ε⟩) (herr : ε.toFull = Exit.err):
    ∃ h, Λ ⊢ ⟨∅ | e⟩ ⇓ ⟨h | .err⟩ := by
  obtain ⟨hs', _, hcase⟩ := frame_subtraction hstep ∅ h (by simp) (by simp)
  rcases hcase with ⟨hstep, _⟩ | ⟨l, hstep, _⟩
  · rw [← herr]
    exact ⟨hs', semantics_preservation hstep⟩
  · exact ⟨hs', semantics_preservation hstep⟩

/-! ### Inadequacy result of RUXt -/

/-- **Adequacy result for refuted type assignments**: a refuted type assignment is
inadequate.

The witness is a well-typed main program (`Summary.witness_safeMain`), and it goes wrong since
the model exhibits a state in which the error postcondition holds, reached from the state the
let-bound programs build up (`Summary.witness_frameStep`). -/
theorem inadequacy {Λ : Library} {e : Expr}
    (hrefuted : Λ.HasRefutedType e) : Λ.Inadequate e := by
  obtain ⟨L, hL, Sctx, hwf, f, φ, hmaps, hsafe, ςs, hpicks,
    εₗ, Ψ, hcall, Ψ', hequiv, Hnok, P, hP, margs, hmodel, rfl
  ⟩ := hrefuted
  obtain ⟨res, vs, hmodel⟩ := Subvariant.semSolver_model_symAsrt.mp hmodel
  set wargs := margs.ulower
  set args : TeleArg (φ.summary f ςs Ψ').ownedTele := wargs.fst.app vs
  obtain hctx := summCtx_soundness hL hwf
  have hshape := φ.summary_wellShaped f ςs Ψ'
    (fun p hp => (hpicks.valid hctx p.1 p.2 hp).wellShaped)
  obtain ⟨-, htc, hux⟩ := source_reachable hL
    hmaps hsafe hctx hwf.inAnonOrder hpicks hcall hequiv
  set T : TyArgs (φ.summary f ςs Ψ').src.arity := P.tys (φ.summary f ςs Ψ').src.arity
  set subvs : SubvArgs.{0} (φ.summary f ςs Ψ').valArity :=
    P.subvArgs (φ.summary f ςs Ψ').valArity wargs.snd
  refine ⟨_, Summary.witness_safeMain hctx hP htc wargs, ?semStep⟩
  case semStep =>
    obtain ⟨h', hΦ⟩ := hmodel
    have hpost : HProp h' ((φ.summary f ςs Ψ').post res args subvs) := by
      rw [Summary.post_apply]; exact hΦ
    obtain ⟨vs, hΨ⟩ := (hequiv.ownedAt (f := f) res _ T subvs h').mp hΦ
    have hcallux := uxTriple_poly.mp (hcall.uxFrameTriple hL)
    obtain ⟨-, -, ε, ⟨hε, -⟩⟩ := hcallux _ subvs _ _ hΨ
    obtain ⟨hp, hpre, ε', hε', hstep⟩ :=
      Summary.uxFrameTriple_triple_iff.mp hux args T subvs res h' hpost
    obtain rfl : ε = ε' := Option.some.inj (hε.symm.trans hε')
    obtain herr : ε.toFull = .err := by
      cases εₗ; contradiction
      · let .unit := res; cases hε; rfl
      · let .loc _ := res; cases hε; rfl
    exact frame_err_preservation (Summary.witness_frameStep hctx hP htc hshape hpre hstep) herr

end RUXt
