import RUXt.Model.Refute
import RUXt.Semantics.Logic.Solver
import RUXt.Semantics.Logic.Basic
import RUXt.Semantics.Summary.Source.Basic
import RUXt.Semantics.Summary.Subvariant.Basic

/-!
# Validity of summaries and summary contexts

The semantics of a summary: the triple it claims (`Summary.triple`), over its symbolic
values and input values followed by its types (`Summary.tripleTele`), and parametric on its
subvariant arguments; the reachability
of its postcondition (`Summary.Reachable`); validity of a summary (`Summary.Valid`) and of a
type space (`SummCtx.Valid`); and the validity of the base summaries.
-/

namespace RUXt

/-! ### Validity of summaries -/

namespace Summary

/-- The resources required of the input values of a summary source, at a tuple of subvariant
arguments: each input value owns what the subvariant argument at its position describes. -/
def pre (ς : Summary) (args : TeleArg ς.ownedTele) (S : SubvArgs.{0} ς.valArity) : Asrt.{0} :=
  ownVals args.snd.toList S.toList
/-- The source body, instantiated at the type arguments and with its formal input variables
replaced by the corresponding values. -/
def expr (ς : Summary) (args : TeleArg ς.ownedTele) (T : TyArgs ς.src.arity) : Expr :=
  (ς.src.fn.body args.fst T).substs ς.src.fn.paramNames (Term.ofVals args.snd.toList)
/-- The postcondition of a summary, as the assertion component of a triple. -/
def post (ς : Summary) (r : Val) (args : TeleArg ς.ownedTele)
    (S : SubvArgs.{0} ς.valArity) : Asrt.{0} :=
  ς.ownedAt r args S
/-- The telescope of the triple a summary claims: its general telescope, followed by the types
its type parameters are instantiated with. -/
abbrev tripleTele (ς : Summary) : Tele.{0} := ς.ownedTele.app (.uniform Ty ς.src.arity)
/-- The triple a summary claims: over its general arguments and the types its type parameters
are instantiated with, and parametric on the subvariant arguments describing its input values,
it runs the source of the summary on its input values, from the resources those values are
required to own (`Summary.pre`) to the resources the postcondition describes. -/
def triple (ς : Summary) (ε : LExit) : SymTriple.{0} (polyTele ς.valArity ς.tripleTele) :=
  polyTriple (fun a S => ς.pre a.fst S) (fun a _ => ς.expr a.fst a.snd) ε
    (fun r a S => ς.post r a.fst S)

/-- The state `[ε : ς.owned]` is reachable from a safe source of the type constructor
`τ`. -/
def Reachable (ς : Summary) (Λ : Library) (τ : TyConsId) (ε : LExit) : Prop :=
  ς.src.fn.ty.Match τ ∧
    ς.src.Typechecks Λ ∧ UXFrameTriple Λ (ς.triple ε)
/-- Semantic interpretation of valid summaries: the postcondition is reachable, the symbolic
values of the source can be supplied, and the source has one parameter per input value of the
postcondition (`Summary.WellShaped`). -/
def Valid (ς : Summary) (Λ : Library) (τ : TyConsId) : Prop :=
  ς.Reachable Λ τ .lok ∧ Nonempty (TeleArg ς.src.teleOf) ∧ ς.WellShaped

end Summary

/-! ### Validity of summary contexts -/

namespace SummCtx

/-- Semantic interpretation of valid summary contexts. -/
def Valid (Λ : Library) (S : SummCtx) : Prop :=
  ∀ τ ς, S.MemTy τ ς → ς.Valid Λ τ

end SummCtx

/-! ## Properties

### Summaries given by a function -/

@[simp] theorem Summary.src_of (src : Source) (fn) : (Summary.of src fn).src = src := rfl
@[simp] theorem Summary.valArity_of (src : Source) (fn) :
    (Summary.of src fn).valArity = src.fn.params.length := rfl
/-- The assertion of a summary built by `Summary.of`: its postcondition applied to the
result value and to both tuples of arguments. -/
@[simp] theorem Summary.ownedAt_of (src : Source) (fn) (r : Val)
    (args : TeleArg (Summary.of src fn).ownedTele)
    (S : SubvArgs.{0} src.fn.params.length) {h : Heap} :
    HProp h ((Summary.of src fn).ownedAt r args S) ↔ HProp h (PolyAsrt.at (fn r) args S) :=
  Iff.rfl

/-! ### Reachability and validity -/

namespace Summary

/-- The semantics of the triple of a summary, unfolded: for every *valid* tuple of typed
subvariants, every state satisfying the postcondition is reached by running the source from
a state satisfying the precondition. -/
theorem uxFrameTriple_triple_iff {ς : Summary} {Λ : Library} {ε : LExit} :
    UXFrameTriple Λ (ς.triple ε) ↔
      ∀ args T S r h',
        HProp h' (ς.post r args S) →
          ∃ h, HProp h (ς.pre args S) ∧
            ∃ εₛ, ε.toExit r = some εₛ ∧ FrameStep Λ h (ς.expr args T) h' εₛ := by
  rw [UXFrameTriple, triple, uxTriple_polyTriple]
  constructor
  · intro h args T S
    simpa only [TeleArg.fst_append, TeleArg.snd_append] using h (args.app T) S
  · intro h a S
    rw [← TeleArg.app_fst_snd a]
    simpa only [TeleArg.fst_append, TeleArg.snd_append] using h a.fst a.snd S

section Accessors
variable {ς : Summary} {Λ : Library} {τ : TyConsId} {ε : LExit}
/-- The source of a reachable summary produces the type constructor it is filed under, up to
the names of the type parameters. -/
theorem Reachable.src_ty (h : ς.Reachable Λ τ ε) : ς.src.fn.ty.Match τ := h.1
/-- A summary reachable at a type constructor is reachable at every matching one. -/
theorem Reachable.of_match {τ' : TyConsId} (h : ς.Reachable Λ τ ε) (hm : τ.Match τ') :
    ς.Reachable Λ τ' ε := ⟨h.src_ty.trans hm, h.2.1, h.2.2⟩
/-- The source of a reachable summary typechecks. -/
theorem Reachable.typechecks (h : ς.Reachable Λ τ ε) : ς.src.Typechecks Λ := h.2.1
/-- The state `[ε : ς.owned]` is reachable from the source of a reachable summary, for every
tuple of types and of subvariant arguments. -/
theorem Reachable.triple (h : ς.Reachable Λ τ ε) :
    UXFrameTriple Λ (ς.triple ε) := h.2.2
/-- The under-approximate reading of the triple of a reachable summary. -/
theorem Reachable.triple_apply (h : ς.Reachable Λ τ ε) :
    ∀ args T S r h',
      HProp h' (ς.post r args S) →
        ∃ hp, HProp hp (ς.pre args S) ∧
          ∃ εₛ, ε.toExit r = some εₛ ∧ FrameStep Λ hp (ς.expr args T) h' εₛ :=
  uxFrameTriple_triple_iff.mp h.triple
/-- A valid summary is reachable. -/
theorem Valid.reachable (h : ς.Valid Λ τ) : ς.Reachable Λ τ .lok := h.1
/-- The source of a valid summary produces the type constructor it is filed under, up to the
names of the type parameters. -/
theorem Valid.src_ty (h : ς.Valid Λ τ) : ς.src.fn.ty.Match τ := h.reachable.src_ty
/-- A summary valid at a type constructor is valid at every matching one: the naming of the
type parameters is immaterial. -/
theorem Valid.of_match {τ' : TyConsId} (h : ς.Valid Λ τ) (hm : τ.Match τ') : ς.Valid Λ τ' :=
  ⟨h.reachable.of_match hm, h.2⟩
/-- The source of a valid summary has one parameter per input value of its postcondition. -/
theorem Valid.wellShaped (h : ς.Valid Λ τ) : ς.WellShaped := h.2.2
/-- The symbolic values of the source of a valid summary can be supplied. -/
theorem Valid.nonempty (h : ς.Valid Λ τ) : Nonempty (TeleArg ς.src.teleOf) := h.2.1
/-- The source of a valid summary typechecks. -/
theorem Valid.typechecks (h : ς.Valid Λ τ) : ς.src.Typechecks Λ := h.reachable.typechecks
/-- The owned resources of a valid summary are reachable by running its source. -/
theorem Valid.triple (h : ς.Valid Λ τ) :
    UXFrameTriple Λ (ς.triple .lok) := h.reachable.triple
/-- The under-approximate reading of the triple of a valid summary. -/
theorem Valid.triple_apply (h : ς.Valid Λ τ) :
    ∀ args T S r h',
      HProp h' (ς.post r args S) →
        ∃ hp, HProp hp (ς.pre args S) ∧
          ∃ εₛ, LExit.lok.toExit r = some εₛ ∧ FrameStep Λ hp (ς.expr args T) h' εₛ :=
  h.reachable.triple_apply
/-- The source of a valid summary satisfies `Source.Ok`. -/
theorem Valid.src_ok (h : ς.Valid Λ τ) : ς.src.Ok Λ :=
  h.typechecks.ok h.nonempty.some
end Accessors

/-- The resources required by a summary at a tuple of arguments: one resource per input
value, read off the subvariant argument at its position. -/
theorem pre_apply (ς : Summary) (S : SubvArgs.{0} ς.valArity) (args : TeleArg ς.ownedTele) :
    ς.pre args S = ownVals args.snd.toList S.toList :=
  rfl
/-- A summary source consuming no input value requires no resources. -/
theorem pre_apply_eq_emp (ς : Summary) (S : SubvArgs.{0} ς.valArity)
    (args : TeleArg ς.ownedTele) (h : args.snd.toList = []) : ς.pre args S = .emp := by
  rw [pre_apply, h]; rfl
/-- The expression a summary runs at a tuple of arguments: the body of its source, at the type
arguments and with the formal parameters replaced by the input values. -/
theorem expr_apply (ς : Summary) (T : TyArgs ς.src.arity) (args : TeleArg ς.ownedTele) :
    ς.expr args T =
      (ς.src.fn.body args.fst T).substs ς.src.fn.paramNames (Term.ofVals args.snd.toList) :=
  rfl
/-- The postcondition of a summary at a tuple of arguments. -/
theorem post_apply (ς : Summary) (S : SubvArgs.{0} ς.valArity)
    (r : Val) (args : TeleArg ς.ownedTele) : ς.post r args S = ς.ownedAt r args S :=
  rfl

/-- A valid summary inhabits a type constructor of exactly as many type arguments as it
supplies to it. -/
theorem resArity_of_valid {ς : Summary} {Λ : Library} {τ : TyConsId} (h : ς.Valid Λ τ) :
    ς.src.resArity = τ.arity := h.src_ty.arity_eq

/-- The source of a base summary has no parameter. -/
@[simp] theorem base_src_params (kind : BaseTy) : (base kind).src.fn.params = [] := by
  cases kind <;> rfl
/-- The result type constructor of a base summary is the base type it describes. -/
@[simp] theorem base_src_ty (kind : BaseTy) : (base kind).src.fn.ty = TyConsId.base kind := by
  cases kind <;> rfl
/-- A base summary consumes no input value. -/
@[simp] theorem base_valArity (kind : BaseTy) : (base kind).valArity = 0 := by
  cases kind <;> rfl
/-- A base summary has no type parameter. -/
@[simp] theorem base_src_arity (kind : BaseTy) : (base kind).src.arity = 0 := by
  cases kind <;> rfl

/-- The resources a base summary owns: its result is the value its symbolic value
describes. -/
@[simp] theorem base_ownedAt_int (r : Val) (args : TeleArg (base .int).ownedTele)
    (S : SubvArgs.{0} (base .int).valArity) {h : Heap} :
    HProp h ((base .int).ownedAt r args S) ↔ HProp h (⌞ r = .int args.1 ⌟ : Asrt.{0}) :=
  Iff.rfl
@[simp] theorem base_ownedAt_bool (r : Val) (args : TeleArg (base .bool).ownedTele)
    (S : SubvArgs.{0} (base .bool).valArity) {h : Heap} :
    HProp h ((base .bool).ownedAt r args S) ↔ HProp h (⌞ r = .bool args.1 ⌟ : Asrt.{0}) :=
  Iff.rfl
@[simp] theorem base_ownedAt_loc (r : Val) (args : TeleArg (base .loc).ownedTele)
    (S : SubvArgs.{0} (base .loc).valArity) {h : Heap} :
    HProp h ((base .loc).ownedAt r args S) ↔ HProp h (⌞ r = .loc args.1 ⌟ : Asrt.{0}) :=
  Iff.rfl
@[simp] theorem base_ownedAt_unit (r : Val) (args : TeleArg (base .unit).ownedTele)
    (S : SubvArgs.{0} (base .unit).valArity) {h : Heap} :
    HProp h ((base .unit).ownedAt r args S) ↔ HProp h (⌞ r = .unit ⌟ : Asrt.{0}) :=
  Iff.rfl

theorem base_valid {Λ : Library} {kind : BaseTy} : (base kind).Valid Λ (.base kind) := by
  have hparams : (base kind).src.fn.params = [] := base_src_params kind
  have hvalid : (base kind).src.fn.Valid := by
    refine ⟨by rw [hparams]; simp, ?_⟩
    intro i hi
    rw [base_src_ty kind, TyConsId.params_base] at hi
    exact absurd hi (List.not_mem_nil)
  refine ⟨⟨?tymatch, ⟨hvalid, ?typechecks⟩, ?triple⟩, ?inhabited, ?shape⟩
  case shape => cases kind <;> rfl
  case tymatch =>
    rw [base_src_ty kind]
  case typechecks =>
    refine fun types args => ⟨?_, ?_, ?_⟩
    · rw [FunTempl.concretise_ty]
      cases kind <;> exact safe_pure
    · rw [FunTempl.concretise_safe]
      cases kind <;> rfl
    · rw [FunImpl.ParamsNodup, FunImpl.paramNames, FunTempl.concretise_params,
        FunTempl.sig_apply_eq_nil hparams, List.map_nil]
      exact List.nodup_nil
  case triple =>
    refine uxFrameTriple_triple_iff.mpr fun args T S v h' hΦ => ?_
    rw [post_apply] at hΦ
    refine ⟨∅, ?_, .ok v, rfl, ?_⟩
    · rw [pre_apply_eq_emp _ _ _ (by cases kind <;> rfl)]
      rfl
    · rw [expr_apply, FunTempl.paramNames_eq_nil hparams, Expr.substs_nil_left]
      revert hΦ
      cases kind <;> simp only [base_ownedAt_int, base_ownedAt_bool, base_ownedAt_loc,
          base_ownedAt_unit] <;>
        rintro ⟨rfl, rfl⟩ <;> exact FrameStep.pure rfl
  case inhabited =>
    cases kind
    · exact ⟨⟨0, .unit⟩⟩
    · exact ⟨⟨false, .unit⟩⟩
    · exact ⟨⟨⟨0, 0⟩, .unit⟩⟩
    · exact ⟨PUnit.unit⟩

/-! ### The identity summary

The summary `Summary.id` runs the identity function on its single input value.  Its source
has one parameter, carrying the identity type constructor, and one type argument — the
argument of the identity type constructor itself, which is the type of both its parameter
and its result.  The identity summary owns exactly what the subvariant argument describing its
input value describes. -/

/-- The signature of the identity source at a type argument: its single parameter `x` gets
that very type. -/
@[simp] theorem id_src_sig (τ₀ : Ty) :
    id.src.fn.sig ⟨τ₀, PUnit.unit⟩ = [("x", τ₀)] := rfl
/-- The identity summary runs the value it is given. -/
@[simp] theorem id_expr (T : TyArgs 1) (v : Val) :
    id.expr ⟨v, PUnit.unit⟩ T = Expr.val v := rfl
/-- The identity summary requires of its input value the resources the subvariant argument it is
given describes. -/
@[simp] theorem id_pre (s : Val → Asrt.{0}) (v : Val) :
    id.pre ⟨v, PUnit.unit⟩ ⟨s, PUnit.unit⟩ = (s v ∗ .emp) := rfl
/-- The identity summary owns what the subvariant argument it is given describes of its input
value, and returns it. -/
@[simp] theorem id_owned (s : Val → Asrt.{0}) (v r : Val) {h : Heap} :
    HProp h (id.ownedAt r ⟨v, PUnit.unit⟩ ⟨s, PUnit.unit⟩) ↔ HProp h (⌞ r = v ⌟ ∗ s v) :=
  Iff.rfl

/-- The postcondition of the identity summary, read at arbitrary arguments: its result is
its single input value `args.snd.1`, which owns the resources its subvariant argument `S.1`
describes. -/
theorem id_ownedAt (r : Val) (args : TeleArg id.ownedTele)
    (S : SubvArgs.{0} id.valArity) {h : Heap} :
    HProp h (id.ownedAt r args S) ↔ HProp h (⌞ r = args.snd.1 ⌟ ∗ S.1 args.snd.1) :=
  Iff.rfl

/-- The identity summary is a valid inhabitant of the identity type constructor: it is
structurally valid, has one parameter per input value, produces its own single type
parameter, concretises to a well-typed implementation, satisfies the frame triple relating
its precondition to its owned resources, and its symbolic values can be supplied. -/
theorem id_valid {Λ : Library} : Summary.id.Valid Λ (.param 0) := by
  refine ⟨⟨rfl, ⟨⟨?params_valid, ?ty_bounded⟩, ?concretise⟩, ?triple⟩, ?inhabited, ?shape⟩
  case shape => rfl
  case params_valid =>
    intro p hp
    obtain rfl := List.mem_singleton.mp (show p ∈ [("x", TyConsId.param 0)] from hp)
    exact ⟨0, Nat.zero_lt_one, rfl⟩
  case ty_bounded =>
    intro i hi
    obtain rfl := List.mem_singleton.mp (show i ∈ [0] from hi)
    exact Nat.zero_lt_one
  case concretise =>
    rintro ⟨τ₀, ⟨⟩⟩ args
    refine ⟨⟨τ₀, ?_, rfl⟩, rfl, ?_⟩
    · exact VarCtx.from_lookup_some (ps := [("x", τ₀)]) (by simp) (by simp)
    · rw [FunImpl.ParamsNodup, FunImpl.paramNames, FunTempl.concretise_params, id_src_sig]
      simp
  case triple =>
    refine uxFrameTriple_triple_iff.mpr ?_
    rintro ⟨val, ⟨⟩⟩ T ⟨s, ⟨⟩⟩ v h' hΦ
    rw [post_apply, id_owned] at hΦ
    obtain ⟨h₁, h₂, rfl, hdisj, ⟨rfl, rfl⟩, hown⟩ := hΦ
    refine ⟨∅ ∪ h₂, ?_, .ok v, rfl, ?_⟩
    · rw [id_pre]
      exact ⟨h₂, ∅, by rw [PFun.empty_union, PFun.union_empty],
        PFun.disjoint_empty_right h₂, hown, rfl⟩
    · rw [id_expr]
      exact FrameStep.pure rfl
  case inhabited => exact ⟨PUnit.unit⟩

end Summary

/-! ### Membership in a summary context -/

namespace SummCtx

/-- Matching type constructors are filed under the same index: a summary picked for one of
them is picked for the other. -/
theorem mem_of_match {S : SummCtx} {τ τ' : TyConsId} {ς : Summary}
    (h : S.MemTy τ ς) (hm : τ.Match τ') : S.MemTy τ' ς := by
  rw [SummCtx.MemTy, ← show τ.anon = τ'.anon from hm]
  exact h
/-- A summary just filed for a type constructor may be picked for it — and, by
`SummCtx.mem_of_match`, for every matching type constructor. -/
theorem mem_update_self (S : SummCtx) (τ : TyConsId) (ς : Summary) :
    (S.update τ ς).MemTy τ ς := by
  rw [SummCtx.MemTy, SummCtx.update, Function.update_self]
  exact List.mem_cons_self
/-- A summary of a type space extended by filing one is either that one — filed for a type
constructor matching the one it is looked up at — or a summary of the original space. -/
theorem mem_update {S : SummCtx} {τ τ' : TyConsId} {ς ς' : Summary}
    (h : (S.update τ' ς').MemTy τ ς) : τ.Match τ' ∧ ς = ς' ∨ S.MemTy τ ς := by
  rw [SummCtx.MemTy, SummCtx.update] at h
  by_cases hτ : τ.Match τ'
  · rw [show τ.anon = τ'.anon from hτ, Function.update_self, List.mem_cons] at h
    refine h.imp (fun h => ⟨hτ, h⟩) fun hin => ?_
    rwa [SummCtx.MemTy, show τ.anon = τ'.anon from hτ]
  · rw [Function.update_of_ne hτ] at h
    exact Or.inr h

/-- Filing a summary keeps the summaries already in the type space available. -/
theorem mem_update_of_mem {S : SummCtx} {τ τ' : TyConsId} {ς ς' : Summary}
    (h : S.MemTy τ ς) : (S.update τ' ς').MemTy τ ς := by
  rw [SummCtx.MemTy, SummCtx.update]
  by_cases hτ : τ.Match τ'
  · rw [show τ.anon = τ'.anon from hτ, Function.update_self]
    exact List.mem_cons_of_mem _ (by rwa [SummCtx.MemTy, show τ.anon = τ'.anon from hτ] at h)
  · rw [Function.update_of_ne hτ]
    exact h

theorem base_valid {Λ : Library} : Valid Λ base := by
  intro τ ς hin
  simp only [base, List.foldr_cons, List.foldr_nil] at hin
  rcases mem_update hin with ⟨hm, rfl⟩ | hin
  · exact Summary.id_valid.of_match hm.symm
  rcases mem_update hin with ⟨hm, rfl⟩ | hin
  · exact Summary.base_valid.of_match hm.symm
  rcases mem_update hin with ⟨hm, rfl⟩ | hin
  · exact Summary.base_valid.of_match hm.symm
  rcases mem_update hin with ⟨hm, rfl⟩ | hin
  · exact Summary.base_valid.of_match hm.symm
  rcases mem_update hin with ⟨hm, rfl⟩ | hin
  · exact Summary.base_valid.of_match hm.symm
  · exact absurd hin List.not_mem_nil

end SummCtx

@[simp] theorem ownAssertions_nil
    (syms : TeleArg (Source.mergedTeleOf (([] : List Summary).map Summary.src)))
    (vals : TeleArg (.uniform Val
      (Source.mergedValArity (([] : List Summary).map Summary.src))))
    (subvs : SubvArgs.{0} (Source.mergedValArity (([] : List Summary).map Summary.src))) :
    ownAssertions [] syms vals subvs = [] := rfl

@[simp] theorem ownAssertions_cons (ς : Summary) (ςs : List Summary)
    (syms : TeleArg (Source.mergedTeleOf ((ς :: ςs).map Summary.src)))
    (vals : TeleArg (.uniform Val (Source.mergedValArity ((ς :: ςs).map Summary.src))))
    (subvs : SubvArgs.{0} (Source.mergedValArity ((ς :: ςs).map Summary.src))) :
    ownAssertions (ς :: ςs) syms vals subvs =
      (fun v => ς.ownedAt v
          (TeleArg.app syms.fst
            ((vals.splitUniform ς.src.fn.params.length
                (Source.mergedValArity (ςs.map Summary.src))).1.reindex Val.unit id ς.valArity))
          ((subvs.splitUniform ς.src.fn.params.length
                (Source.mergedValArity (ςs.map Summary.src))).1.reindex default id ς.valArity))
        :: ownAssertions ςs syms.snd
            (vals.splitUniform ς.src.fn.params.length
              (Source.mergedValArity (ςs.map Summary.src))).2
            (subvs.splitUniform ς.src.fn.params.length
              (Source.mergedValArity (ςs.map Summary.src))).2 := rfl

/-- There is one assertion per supplied summary. -/
@[simp] theorem length_ownAssertions :
    ∀ (ςs : List Summary)
      (syms : TeleArg (Source.mergedTeleOf (ςs.map Summary.src)))
      (vals : TeleArg (.uniform Val (Source.mergedValArity (ςs.map Summary.src))))
      (subvs : SubvArgs.{0} (Source.mergedValArity (ςs.map Summary.src))),
      (ownAssertions ςs syms vals subvs).length = ςs.length
  | [], _, _, _ => rfl
  | ς :: ςs, syms, vals, subvs => by
      rw [ownAssertions_cons, List.length_cons, List.length_cons, length_ownAssertions ςs]

/-! ### Supplying the symbolic values of merged sources -/

/-- The symbolic values of a list of sources can be supplied as soon as those of each of them
can. -/
theorem Source.nonempty_mergedTeleOf :
    ∀ {srcs : List Source}, (∀ s ∈ srcs, Nonempty (TeleArg s.teleOf)) →
      Nonempty (TeleArg (Source.mergedTeleOf srcs))
  | [], _ => ⟨PUnit.unit⟩
  | s :: _, h => ⟨TeleArg.app (h s List.mem_cons_self).some
      (nonempty_mergedTeleOf fun s' hs' => h s' (List.mem_cons_of_mem _ hs')).some⟩

end RUXt
