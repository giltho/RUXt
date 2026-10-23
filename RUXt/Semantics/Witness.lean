import RUXt.Model.Witness
import RUXt.Semantics.Summary.Basic
import RUXt.Semantics.Summary.Source.Specialise

/-!
# The witness program of a refutation

The semantics of the witness program `Source.witness` of a source at a family of picks: the
picked summaries have no parameter and their sources realise the descriptions they give
(`TypePicks.body_realises`, `TypePicks.runs_picks`); every specialisation step, and so the whole
fold, typechecks and reproduces the behaviour of the source it specialises
(`TypePicks.specFoldFn_spec`, `TypePicks.specFoldFn_frameStep`); hence the witness reproduces the
behaviour of the body on the input values (`Summary.witness_frameStep`) and is a well-typed main
program (`Summary.witness_safeMain`).
-/

namespace RUXt

open scoped PFun

/-! ## Programs realising a description -/

/-- A program *realises* a description at a value: from the empty heap it reaches every
state the description allows of that value, producing it. -/
def Realises (Λ : Library) (e : Expr) (P : Val → Asrt.{0}) (v : Val) : Prop :=
  ∀ h, HProp h (P v) → Λ ⊢ ⟨∅ | e⟩ ⇓ᵢ ⟨h | .ok v⟩

/-! ## The programs of the picks

A family of picks available in a valid type space (`TypePicks.Safe`) picks, for every type
parameter of the source, valid summaries without type parameter filed for the type constructor
of a concrete type (`TypePicks.IsPick`).  Such a summary has no parameter either: every
parameter of a valid source carries one of its type parameters (`TypePicks.params_eq_nil`). -/

namespace TypePicks

/-- The types a family of picks supplies for `n` type parameters. -/
def tys (P : TypePicks) (n : ℕ) : TyArgs n := TyArgs.ofListPad n P.types

/-- The family of picks describing every type parameter of the source `s` by the unit type, and
every parameter by the summary of unit values. -/
def unit (s : Source) : TypePicks :=
  ⟨List.replicate s.arity Ty.unit, s.fn.params.map fun p => (p.2, Summary.base .unit)⟩

/-- A summary may be picked for the concrete type `τ` in the type space `S`: it is filed there
for the type constructor of `τ`, and has no type parameter. -/
def IsPick (S : SummCtx) (τ : Ty) (ς : Summary) : Prop :=
  S.MemTy τ.consId ς ∧ ς.src.arity = 0

/-- Every summary picked for the first `n` type parameters may be picked for the type picked
alongside it.  This is the part of
`TypePicks.Safe` that only depends on the type arity of the source. -/
def Avail (P : TypePicks) (S : SummCtx) (n : ℕ) : Prop :=
  ∀ i < n, ∀ ς ∈ (P.pick i).2, IsPick S (P.pick i).1 ς

/-- A family of picks available for a source picks summaries that may be picked. -/
theorem Safe.avail {P : TypePicks} {S : SummCtx} {s : Source} (hP : P.Safe S s) :
    P.Avail S s.arity :=
  fun i hi => hP.2.2 i hi

/-- The summaries picked at the parameters carrying a type parameter are among the picked
summaries. -/
theorem mem_of_mem_pinned {i : TyIdx} {ς : Summary} {ςs : Picks}
    (h : ς ∈ (ςs.filter (·.1 == .param i)).map Prod.snd) : ς ∈ ςs.map Prod.snd :=
  (List.filter_sublist.map _).subset h

/-- There are as many summaries picked for the parameters carrying `i` as parameters carrying
`i`, when the summaries are picked for the type constructors the parameters carry. -/
theorem length_pinned (i : TyIdx) :
    ∀ (ps : List (PVar × TyConsId)) (ςs : Picks), ςs.tyCons = ps.map Prod.snd →
      ((ςs.filter (·.1 == .param i)).map Prod.snd).length
        = (ps.filter fun p => p.2 == .param i).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Picks.tyCons] at h
  | _ :: _, [], h => by simp [Picks.tyCons] at h
  | p :: ps, (c, ς) :: ςs, h => by
    have ih := length_pinned i ps ςs (List.cons.inj h).2
    simp only [Picks.tyCons, List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.length_map] at ih
    by_cases hc : p.2 = .param i <;> simp [hc, ih]

/-- A family of picks available for a source picks one summary per parameter carrying each
type parameter. -/
theorem Safe.length_eq {P : TypePicks} {S : SummCtx} {s : Source} (hP : P.Safe S s) :
    ∀ i < s.arity, (P.pick i).2.length = (s.specParams i).length :=
  fun i _ => length_pinned i s.fn.params P.summs hP.2.1

variable {Λ : Library} {S : SummCtx} {τ : Ty} {ς : Summary}

/-- A picked summary is valid, at the type constructor of the type it is picked for. -/
theorem valid (hctx : S.Valid Λ) (hς : IsPick S τ ς) : ς.Valid Λ τ.consId :=
  hctx _ _ hς.1

/-- The source of a picked summary has no parameter: it has no type parameter, and every
parameter of a valid source carries one of its type parameters. -/
theorem params_eq_nil (hctx : S.Valid Λ) (hς : IsPick S τ ς) : ς.src.fn.params = [] := by
  obtain ⟨hparams, -⟩ := (valid hctx hς).typechecks.1
  refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
  obtain ⟨j, hj, -⟩ := hparams q hq
  rw [hς.2] at hj
  exact Nat.not_lt_zero _ hj

/-- The source of a picked summary has no parameter name. -/
theorem paramNames_eq_nil (hctx : S.Valid Λ) (hς : IsPick S τ ς) : ς.src.fn.paramNames = [] :=
  FunTempl.paramNames_eq_nil (params_eq_nil hctx hς)

/-- **The program of a pick realises its description**: the body of the source of a picked
summary, at any symbolic values `a`, reaches from the empty heap every state the postcondition
of that summary at `a` describes of a value, producing that value. -/
theorem body_realises (hctx : S.Valid Λ) (hς : IsPick S τ ς)
    (a : TeleArg ς.src.teleOf) (T : TyArgs ς.src.arity) (v : Val) :
    Realises Λ (ς.src.fn.body a T)
      (fun v => ς.ownedAt v (TeleArg.app a (TeleArg.replicate _ Val.unit))
        (TeleArg.replicate _ default)) v := by
  intro h hh
  obtain ⟨hp₀, hpre, ε, hε, hstep⟩ :=
    (valid hctx hς).triple_apply (TeleArg.app a (TeleArg.replicate _ Val.unit))
      T (TeleArg.replicate _ default) v h hh
  obtain rfl : ε = .ok v := Option.some.inj hε.symm
  have hnil : (TeleArg.app a (TeleArg.replicate _ Val.unit) : TeleArg ς.ownedTele).snd.toList
      = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [TeleArg.toList_length, ← (valid hctx hς).wellShaped, params_eq_nil hctx hς,
      List.length_nil]
  obtain rfl : hp₀ = ∅ := by
    rwa [Summary.pre_apply_eq_emp _ _ _ hnil, hProp_emp] at hpre
  rw [Summary.expr_apply, paramNames_eq_nil hctx hς, Expr.substs_nil_left,
    TeleArg.fst_append] at hstep
  exact hstep

/-- The anonymous form of a constructor using no type parameter is that constructor. -/
theorem anon_of_params_nil {c : TyConsId} (h : c.params = []) : c.anon = c := by
  rw [TyConsId.anon]
  refine Eq.trans (TyConsId.rename_congr (σ := fun i => i) c ?_) (TyConsId.rename_id c)
  intro i hi
  rw [h] at hi
  exact absurd hi (by simp)

/-- The source of a picked summary produces the type constructor of the type it is picked
for. -/
theorem src_ty_eq (hctx : S.Valid Λ) (hς : IsPick S τ ς) : ς.src.fn.ty = τ.consId := by
  have hmatch := (valid hctx hς).src_ty
  have hparams : ς.src.fn.ty.params = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [← TyConsId.arity, hmatch.arity_eq, TyConsId.arity, TyConsId.params_consId]
    rfl
  rw [← anon_of_params_nil hparams, ← anon_of_params_nil (TyConsId.params_consId τ)]
  exact hmatch

/-! ### The picks describing the unit type -/

/-- The unit picks for a source are available for it in every type space holding the summary
of unit values. -/
theorem unit_safe {s : Source} (h : S.MemTy (.base .unit) (Summary.base .unit)) :
    (TypePicks.unit s).Safe S s := by
  refine ⟨by simp [TypePicks.unit], by simp [TypePicks.unit, Picks.tyCons, FunTempl.paramCons],
    fun i hi ς hς => ?_⟩
  have hty : ((TypePicks.unit s).pick i).1 = Ty.unit := by
    simp [TypePicks.pick, TypePicks.unit, List.getD_eq_getElem?_getD, hi]
  have hbase : ς = Summary.base .unit := by
    have := mem_of_mem_pinned hς
    simp only [TypePicks.unit, List.map_map, List.mem_map] at this
    obtain ⟨_, -, rfl⟩ := this
    rfl
  rw [hty, hbase]
  exact ⟨h, Summary.base_src_arity .unit⟩

/-! ## The types and resources the picks describe -/

/-- The type a family of picks supplies for a type parameter is the type picked for it. -/
theorem get_tys (P : TypePicks) {n i : ℕ} (hi : i < n) :
    (P.tys n).get i = (P.pick i).1 := by
  rw [TyArgs.get, tys, TyArgs.ofListPad, TeleArg.ofListPad, TeleArg.toList_transport,
    TeleArg.toList_ofList, pick, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi]
  rcases Nat.lt_or_ge i P.types.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_replicate, if_pos (by omega),
      List.getElem?_eq_none h]
    rfl

/-- The subvariant arguments of the parameters carrying the type constructors `cs`, read off the
descriptions `D` of the type parameters: a parameter carrying the type parameter `i` takes the
next description of `D i`, and any other parameter the default one. -/
def gatherSubvs : (TyIdx → List (Val → Asrt.{0})) → List TyConsId → List (Val → Asrt.{0})
  | _, [] => []
  | D, .param i :: cs => (D i).headD default :: gatherSubvs (Function.update D i (D i).tail) cs
  | D, _ :: cs => default :: gatherSubvs D cs

/-- Updating the descriptions of a type parameter none of the parameters carries does not
change the subvariant arguments of the parameters. -/
theorem gatherSubvs_update_of_notMem (k : TyIdx) (l : List (Val → Asrt.{0})) :
    ∀ (cs : List TyConsId) (D : TyIdx → List (Val → Asrt.{0})),
      (∀ c ∈ cs, c ≠ .param k) →
      gatherSubvs (Function.update D k l) cs = gatherSubvs D cs := by
  intro cs
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro D hcs
    have hcs' : ∀ c ∈ cs, c ≠ .param k := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    cases c with
    | param i =>
      have hik : i ≠ k := fun h => hcs _ List.mem_cons_self (h ▸ rfl)
      simp only [gatherSubvs, Function.update_of_ne hik]
      rw [Function.update_comm hik.symm, ih _ hcs']
    | base _ | custom _ _ => simp only [gatherSubvs, ih _ hcs']

/-- **The subvariant arguments of the parameters are woven** from those of the parameters
carrying the type parameter `k` — the descriptions of `k`, one per such parameter — and those of
the other parameters. -/
theorem gatherSubvs_weave (k : TyIdx) :
    ∀ (ps : List (PVar × TyConsId)) (D : TyIdx → List (Val → Asrt.{0})),
      (D k).length = (ps.filter fun p => p.2 == .param k).length →
      gatherSubvs D (ps.map Prod.snd)
        = weave default k (gatherSubvs D ((ps.filter fun p => p.2 != .param k).map Prod.snd))
            (D k) ps := by
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro D hlen
    obtain ⟨x, c⟩ := p
    by_cases hc : c = .param k
    · subst hc
      rw [List.filter_cons_of_pos (by simp), List.length_cons] at hlen
      rw [List.filter_cons_of_neg (by simp), weave_cons_pos _ _ _ rfl, List.map_cons]
      simp only [gatherSubvs]
      rw [ih (Function.update D k (D k).tail) (by simp [hlen]), Function.update_self,
        gatherSubvs_update_of_notMem k _ _ D (fun c hc => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
          simpa using (List.mem_filter.mp hq).2)]
    · rw [List.filter_cons_of_neg (by simpa using hc)] at hlen
      rw [List.filter_cons_of_pos (by simpa using hc), weave_cons_neg _ _ _ hc, List.map_cons,
        List.map_cons]
      cases c with
      | param i =>
        have hik : i ≠ k := fun h => hc (h ▸ rfl)
        simp only [gatherSubvs, List.headD_cons, List.tail_cons]
        rw [ih _ (by rw [Function.update_of_ne hik.symm]; exact hlen),
          Function.update_of_ne hik.symm]
      | base _ | custom _ _ =>
        simp only [gatherSubvs, List.headD_cons, List.tail_cons]
        rw [ih _ hlen]

/-- The postconditions of summaries without type parameter, each at its own symbolic values
from `args`, as assertions on its result value: the subvariant arguments the picks supply, as a
list. -/
def posts : (ςs : List Summary) → TeleArg (Source.mergedTeleOf (ςs.map (·.src))) →
    List (Val → Asrt.{0})
  | [], _ => []
  | ς :: ςs, args =>
    let post v :=
      let vals := .replicate ς.valArity .unit
      ς.ownedAt v (args.fst.app vals) (.replicate ς.valArity default)
    post :: posts ςs args.snd

/-- The subvariant arguments the picks supply, for as many arguments as picked summaries, are
the postconditions of the picked summaries. -/
theorem toList_subvArgs :
    ∀ (P : TypePicks) (n : ℕ) (a : TeleArg P.summsTele), P.summs.length = n →
      (P.subvArgs n a).toList = posts (P.summs.map Prod.snd) a
  | ⟨_, []⟩, _, _, h => by subst h; rfl
  | ⟨_, _ :: _⟩, 0, _, h => by simp at h
  | ⟨τs, (_, ς) :: ςs⟩, n + 1, a, h => by
    show _ :: (subvArgs ⟨τs, ςs⟩ n a.snd).toList = _ :: posts (ςs.map Prod.snd) a.snd
    rw [toList_subvArgs ⟨τs, ςs⟩ n a.snd (by simpa using h)]

/-- A list of summaries gives one description per summary. -/
@[simp] theorem length_posts :
    ∀ (ςs : List Summary) (a : TeleArg (Source.mergedTeleOf (ςs.map (·.src)))),
      (posts ςs a).length = ςs.length
  | [], _ => rfl
  | _ :: ςs, a => by
    show (posts ςs a.snd).length + 1 = ςs.length + 1
    rw [length_posts ςs a.snd]

/-- The postconditions of the summaries picked at the parameters carrying `i`, when the first
parameter carries `i`: that of the first summary, then those picked at the other parameters. -/
theorem posts_pinnedArgs_cons_pos {i : TyIdx} {c : TyConsId} {ς : Summary} {ςs : Picks}
    (a : TeleArg (ς.src.teleOf.app
      (Source.mergedTeleOf ((ςs.map Prod.snd).map fun ς' : Summary => ς'.src))))
    (hc : c = .param i) :
    posts (((c, ς) :: ςs |>.filter (·.1 == .param i)).map Prod.snd)
        (pinnedArgs i (ςs := (c, ς) :: ςs) a)
      = (posts ((c, ς) :: ςs |>.map Prod.snd) a).headD default
          :: posts ((ςs.filter (·.1 == .param i)).map Prod.snd) (pinnedArgs i a.snd) := by
  dsimp only [List.filter, pinnedArgs, id]
  have hb : (c == .param i) = true := by simp [hc]
  generalize (c == .param i) = b at hb ⊢
  subst hb
  simp only [posts, List.map_cons, TeleArg.fst_append, TeleArg.snd_append,
    List.headD_cons]

/-- The postconditions of the summaries picked at the parameters carrying `i`, when the first
parameter does not carry `i`: those picked at the other parameters. -/
theorem posts_pinnedArgs_cons_neg {i : TyIdx} {c : TyConsId} {ς : Summary} {ςs : Picks}
    (a : TeleArg (ς.src.teleOf.app
      (Source.mergedTeleOf ((ςs.map Prod.snd).map fun ς' : Summary => ς'.src))))
    (hc : c ≠ .param i) :
    posts (((c, ς) :: ςs |>.filter (·.1 == .param i)).map Prod.snd)
        (pinnedArgs i (ςs := (c, ς) :: ςs) a)
      = posts ((ςs.filter (·.1 == .param i)).map Prod.snd) (pinnedArgs i a.snd) := by
  dsimp only [List.filter, pinnedArgs, id]
  have hb : (c == .param i) = false := by simp [hc]
  generalize (c == .param i) = b at hb ⊢
  subst hb
  rfl

/-- **The subvariant arguments the picks supply are gathered by type parameter**, when every
parameter carries a type parameter. -/
theorem gatherSubvs_pinned :
    ∀ (ςs : Picks) (a : TeleArg (Source.mergedTeleOf ((ςs.map Prod.snd).map (·.src)))),
      (∀ c ∈ ςs.tyCons, ∃ i, c = .param i) →
      gatherSubvs (fun i => posts ((ςs.filter (·.1 == .param i)).map Prod.snd)
          (pinnedArgs i a)) ςs.tyCons = posts (ςs.map Prod.snd) a
  | [], _, _ => rfl
  | (c, ς) :: ςs, a, hcs => by
    obtain ⟨j, rfl⟩ := hcs c List.mem_cons_self
    have hD : Function.update (fun i => posts ((((.param j, ς) :: ςs).filter
            (·.1 == .param i)).map Prod.snd) (pinnedArgs i (ςs := (.param j, ς) :: ςs) a)) j
          (posts ((((.param j, ς) :: ςs).filter (·.1 == .param j)).map Prod.snd)
            (pinnedArgs j (ςs := (.param j, ς) :: ςs) a)).tail
        = fun i => posts ((ςs.filter (·.1 == .param i)).map Prod.snd)
            (pinnedArgs i a.snd) := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, posts_pinnedArgs_cons_pos a rfl, List.tail_cons]
      · rw [Function.update_of_ne hij, posts_pinnedArgs_cons_neg a
          fun h => hij (TyConsId.param.inj h).symm]
    show (posts ((((.param j, ς) :: ςs).filter (·.1 == .param j)).map Prod.snd)
        (pinnedArgs j (ςs := (.param j, ς) :: ςs) a)).headD default
          :: gatherSubvs _ (Picks.tyCons ςs) = _
    rw [hD, gatherSubvs_pinned ςs a.snd (fun c hc => hcs c (List.mem_cons_of_mem _ hc)),
      posts_pinnedArgs_cons_pos a rfl, List.headD_cons]
    rfl

end TypePicks

/-- **The resources the input values of a summary own** under the subvariant arguments the
picks supply: the postconditions picked for their parameters, gathered by type parameter. -/
theorem Summary.pre_subvArgs {ς : Summary} {P : TypePicks} (a : TeleArg P.summsTele)
    (hcons : P.summs.tyCons = ς.src.fn.paramCons) (hvalid : ς.src.fn.Valid)
    (hshape : ς.WellShaped) (args : TeleArg ς.ownedTele) :
    ς.pre args (P.subvArgs ς.valArity a)
      = ownVals args.snd.toList (TypePicks.gatherSubvs
          (fun i => TypePicks.posts ((P.summs.filter (·.1 == .param i)).map Prod.snd)
            (pinnedArgs i a))
          ς.src.fn.paramCons) := by
  rw [← hcons, TypePicks.gatherSubvs_pinned _ a (fun c hc => ?_), Summary.pre_apply,
    TypePicks.toList_subvArgs]
  · rw [← List.length_map (f := Prod.fst), ← Picks.tyCons, hcons, FunTempl.length_paramCons]
    exact hshape
  · rw [hcons] at hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, -, hpj⟩ := hvalid.1 p hp
    exact ⟨j, hpj⟩

/-! ## The sources the picks bind

The sources of picked summaries take no input value, have no type parameter and satisfy
`Source.Ok`; each of them reaches, from the empty heap, the state the description it gives
allows (`TypePicks.runs_picks`). -/

namespace TypePicks

variable {Λ : Library} {S : SummCtx} {τ : Ty} {ς : Summary}

/-- **The source of a pick satisfies `Source.Ok`**: it typechecks and has no parameter. -/
theorem src_ok (hctx : S.Valid Λ) (hς : IsPick S τ ς) : ς.src.Ok Λ :=
  ⟨(valid hctx hς).typechecks, by rw [paramNames_eq_nil hctx hς]; exact List.nodup_nil⟩

/-- A source without type parameter has no free type parameter. -/
theorem freeArity_eq_zero {s : Source} (h : s.arity = 0) : s.freeArity = 0 := by
  obtain ⟨tt, a, fn⟩ := s
  subst h
  rfl

/-- The sources of picked summaries take no input value. -/
theorem mergedValArity_picks (hctx : S.Valid Λ) :
    ∀ (ςs : List Summary), (∀ ς ∈ ςs, IsPick S τ ς) →
      Source.mergedValArity (ςs.map (·.src)) = 0
  | [], _ => rfl
  | ς :: ςs, h => by
    show ς.src.fn.params.length + Source.mergedValArity (ςs.map (·.src)) = 0
    rw [params_eq_nil hctx (h ς List.mem_cons_self),
      mergedValArity_picks hctx ςs fun ς' h' => h ς' (List.mem_cons_of_mem _ h')]
    rfl

/-- The sources of picked summaries have no type parameter. -/
theorem mergedFreeArity_picks :
    ∀ (ςs : List Summary), (∀ ς ∈ ςs, IsPick S τ ς) →
      Source.mergedFreeArity (ςs.map (·.src)) = 0
  | [], _ => rfl
  | ς :: ςs, h => by
    show ς.src.freeArity + Source.mergedFreeArity (ςs.map (·.src)) = 0
    rw [freeArity_eq_zero (h ς List.mem_cons_self).2,
      mergedFreeArity_picks ςs fun ς' h' => h ς' (List.mem_cons_of_mem _ h')]

/-- **The sources of the picked summaries run into the states their descriptions allow**, from
the empty heap, into disjoint pieces of the heap. -/
theorem runs_picks (hctx : S.Valid Λ) {N : ℕ} {types : TyArgs N} :
    ∀ (ςs : List Summary), (∀ ς ∈ ςs, IsPick S τ ς) →
      ∀ (a : TeleArg (Source.mergedTeleOf (ςs.map (·.src))))
      (osels : List (List TyIdx)) (base : ℕ)
      (values : TeleArg (Tele.uniform Val (Source.mergedValArity (ςs.map (·.src)))))
      (subvs : List (Val → Asrt.{0})) (rs : List Val) (h : Heap),
      rs.length = ςs.length →
      HProp h (ownVals rs (posts ςs a)) →
      Source.Runs Λ types (ςs.map (·.src)) osels base a values subvs rs ∅ h := by
  intro ςs
  induction ςs with
  | nil =>
    intro _ a osels base values subvs rs h hlen hh
    obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨rfl, rfl, hh⟩
  | cons ς ςs ih =>
    intro hςs a osels base values subvs rs h hlen hh
    have hς := hςs ς List.mem_cons_self
    cases rs with
    | nil => simp at hlen
    | cons v rs =>
      rw [show posts (ς :: ςs) a = _ :: posts ςs a.snd from rfl, ownVals_cons, List.headD_cons,
        List.tail_cons] at hh
      obtain ⟨h₁, h₂, rfl, hdisj, hh₁, hh₂⟩ := hh
      have hnil : (values.splitUniform ς.src.fn.params.length
          (Source.mergedValArity (ςs.map (·.src)))).1.toList = [] :=
        List.eq_nil_of_length_eq_zero (by
          rw [TeleArg.toList_length, params_eq_nil hctx hς]; rfl)
      refine ⟨v, rs, ∅, ∅, h₁, h₂, rfl, (PFun.empty_union ∅).symm, rfl, hdisj, ?own, ?step,
        ?rest⟩
      case own =>
        rw [hnil]
        exact hProp_emp.mpr rfl
      case step =>
        rw [paramNames_eq_nil hctx hς, Expr.substs_nil_left]
        exact body_realises hctx hς _ _ v h₁ hh₁
      case rest =>
        exact ih (fun ς' h' => hςs ς' (List.mem_cons_of_mem _ h')) a.snd _ _ _ _ rs h₂
          (by simpa using hlen) hh₂

end TypePicks

/-! ## The fully specialised source has no type parameter

Every step removes the type parameter it pins and adds none: the pinned constructor is that of a
concrete type, whose constructor uses no type parameter (`TyConsId.params_consId`), and the
sources bound for it have no type parameter. -/

namespace TypePicks

variable {S : SummCtx} {P : TypePicks} {m : ℕ}

/-- A step removes the type parameter it pins, and adds none: the pinned constructor is that of
a concrete type, and the sources bound for it have no type parameter. -/
theorem specStep_arity {k : ℕ} (hP : P.Avail S (k + 1)) (s : Source) :
    (P.specStep m k s).arity = s.arity - 1 := by
  show s.arity - 1 + (P.pick k).1.consId.arity
    + Source.mergedFreeArity ((P.pick k).2.map (·.src)) = _
  rw [mergedFreeArity_picks _ (hP k (Nat.lt_succ_self k)), TyConsId.arity,
    TyConsId.params_consId]
  rfl

/-- Specialising the first `k` type parameters removes `k` type parameters. -/
theorem specFoldFn_arity :
    ∀ (k : ℕ) (s : Source), P.Avail S k →
      (P.specFoldFn m k s).1 = s.arity - k
  | 0, _, _ => rfl
  | k + 1, s, hP => by
    show (P.specFoldFn m k (P.specStep m k s)).1 = _
    rw [specFoldFn_arity k _ (fun i hi => hP i (by omega)), specStep_arity hP]
    omega

/-- **A source specialised at all of its type parameters has type arity `0`.** -/
theorem specialiseTypes_arity_self (s : Source) (hP : P.Safe S s) :
    (s.specialiseTypes P).arity = 0 := by
  show (P.specFoldFn _ s.arity s).1 = 0
  rw [specFoldFn_arity _ _ hP.avail]
  exact Nat.sub_self _

end TypePicks

/-! ## The specialisations the witness is built by

Each step of `Source.specialiseTypes` is an instance of `Source.specialise`, so it typechecks
and reproduces the behaviour of the source it specialises (`TypePicks.specStep_typechecks`,
`TypePicks.specStep_frameStep`); so does the whole fold (`TypePicks.specFoldFn_spec`,
`TypePicks.specFoldFn_frameStep`). -/

/-- Input values supplied at a list of parameters, taken apart into those supplied at the
parameters carrying the type parameter `i` and the others: the values are woven back from those
two groups (`weave`). -/
theorem Source.exists_weave (i : TyIdx) :
    ∀ (ps : List (PVar × TyConsId)) (vals : List Val), vals.length = ps.length →
      ∃ rs vs : List Val, weave Val.unit i vs rs ps = vals ∧
        rs.length = (ps.filter fun p => p.2 == TyConsId.param i).length ∧
        vs.length = (ps.filter fun p => p.2 != TyConsId.param i).length := by
  intro ps
  induction ps with
  | nil =>
    intro vals hlen
    obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons p ps ih =>
    intro vals hlen
    cases vals with
    | nil => simp at hlen
    | cons v vals =>
      obtain ⟨rs, vs, hw, hrs, hvs⟩ := ih vals (by simpa using hlen)
      by_cases hp : p.2 = TyConsId.param i
      · refine ⟨v :: rs, vs, ?_, ?_, ?_⟩
        · rw [weave_cons_pos ps vs _ hp, List.headD_cons, List.tail_cons, hw]
        · rw [List.filter_cons_of_pos (by simpa using hp), List.length_cons, List.length_cons,
            hrs]
        · rw [List.filter_cons_of_neg (by simpa using hp), hvs]
      · refine ⟨rs, v :: vs, ?_, ?_, ?_⟩
        · rw [weave_cons_neg ps _ rs hp, List.headD_cons, List.tail_cons, hw]
        · rw [List.filter_cons_of_neg (by simpa using hp), hrs]
        · rw [List.filter_cons_of_pos (by simpa using hp), List.length_cons, List.length_cons,
            hvs]

namespace TypePicks

variable {Λ : Library} {S : SummCtx} {P : TypePicks} {m : ℕ}

/-! ### One specialisation step -/

section Step

variable {k : ℕ} {s : Source}

/-- The constructor of a concrete type is in anonymous form: it uses no type parameter. -/
theorem consId_anon (τ : Ty) : τ.consId.anon = τ.consId :=
  anon_of_params_nil (TyConsId.params_consId τ)

/-- A property of the sources of the picks holds of the sources a step binds. -/
theorem forall_srcs (hP : P.Avail S (k + 1)) {p : Source → Prop}
    (h : ∀ ς, IsPick S (P.pick k).1 ς → p ς.src) : ∀ s' ∈ (P.pick k).2.map (·.src), p s' := by
  intro s' hs'
  obtain ⟨ς, hς, rfl⟩ := List.mem_map.mp hs'
  exact h ς (hP k (Nat.lt_succ_self k) ς hς)

/-- The sources a step binds produce the constructor it pins the type parameter to. -/
theorem specStep_srcs_match (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) :
    ∀ s' ∈ (P.pick k).2.map (·.src), s'.fn.ty.Match (P.pick k).1.consId :=
  forall_srcs hP fun ς hς => by rw [src_ty_eq hctx hς]

/-- The sources a step binds name their type parameters in anonymous order: they use none. -/
theorem specStep_srcs_inAnonOrder (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) :
    ∀ s' ∈ (P.pick k).2.map (·.src), s'.fn.ty.InAnonOrder :=
  forall_srcs hP fun ς hς => by
    rw [src_ty_eq hctx hς, TyConsId.InAnonOrder, TyConsId.arity, TyConsId.params_consId]
    rfl

/-- The sources a step binds are acceptable to the specialisation. -/
theorem specStep_srcs_ok (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) :
    ∀ s' ∈ (P.pick k).2.map (·.src), s'.Ok Λ :=
  forall_srcs hP fun _ hς => src_ok hctx hς

/-- The sources a step binds have no parameter name. -/
theorem specStep_srcs_paramNames (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) :
    ∀ s' ∈ (P.pick k).2.map (·.src), ∀ y ∈ s'.fn.paramNames, y.length ≤ m :=
  forall_srcs hP fun _ hς => by simp [paramNames_eq_nil hctx hς]

/-- The parameters of a source specialised by a step at its last type parameter: the ones it
keeps, unchanged — the pinned parameters are let-bound, the bound sources take no input value,
and the type parameters the kept ones carry stay in place. -/
theorem specStep_params (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) (hvalid : s.fn.Valid)
    (harity : s.arity = k + 1) :
    (P.specStep m k s).fn.params = s.restParams k := by
  have hnil : ∀ cs n, boundParams m cs n ((P.pick k).2.map (·.src)) = [] := fun _ _ =>
    List.eq_nil_of_length_eq_zero (by
      rw [Source.length_boundParams, mergedValArity_picks hctx _ (hP k (Nat.lt_succ_self k))])
  show (s.pinnedParams k (P.pick k).1.consId).2
    ++ boundParams m _ _ ((P.pick k).2.map (·.src)) = _
  rw [Source.pinnedParams_snd, hnil, List.append_nil]
  refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
  rw [Source.restParams, List.mem_filter] at hp
  obtain ⟨j, hj, hpj⟩ := hvalid.1 p hp.1
  have hne : ¬ j = k := fun h => by simp [hpj, h] at hp
  have hlt : j < k := by omega
  rw [hpj, TyConsId.substCons_param, TyConsId.specSubst, if_neg hne,
    if_pos hlt, TyConsId.keptIdx, if_pos hlt, ← hpj]
  rfl

/-- The parameter names a step keeps. -/
theorem specStep_paramNames (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) (hvalid : s.fn.Valid)
    (harity : s.arity = k + 1) :
    (P.specStep m k s).fn.paramNames = s.restVars k := by
  rw [FunTempl.paramNames, specStep_params hctx hP hvalid harity]
  rfl

/-- The parameters carrying another type parameter are unchanged by a step. -/
theorem specStep_specParams (hctx : S.Valid Λ) (hP : P.Avail S (k + 1)) (hvalid : s.fn.Valid)
    (harity : s.arity = k + 1) {j : TyIdx} (hj : j ≠ k) :
    (P.specStep m k s).specParams j = s.specParams j := by
  rw [Source.specParams, specStep_params hctx hP hvalid harity, Source.restParams,
    Source.specParams, List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  by_cases h : p.2 = TyConsId.param j
  · simp [h, hj]
  · simp [h]

/-- The type arguments the source a step specialises is run at, when the specialised source is
run at the picked types: the picked types. -/
theorem specTyArgs_tys (harity : s.arity = k + 1) {M : ℕ} (hM : k ≤ M) :
    s.specTyArgs k (P.pick k).1.consId (P.tys M) = P.tys s.arity := by
  have hk : k < s.arity := by omega
  refine TyArgs.ext fun j hj => ?_
  rw [get_tys P hj, Source.specTyArgs_eq (consId_anon _) hk, TyArgs.get,
    TeleArg.getD_toList_insertUniformPred _ Ty.unit k hk _ j]
  by_cases hjk : j = k
  · rw [if_pos hjk, TyConsId.shiftTo_consId, TyConsId.concretise_consId, hjk]
  · have hlt : j < k := by omega
    have hj' : j < s.arity - 1 := by omega
    have hjM : j < M := by omega
    rw [if_neg hjk, if_pos hlt, ← TyArgs.get, TyArgs.get_reindex hj', TyConsId.keptIdx,
      if_pos hlt]
    exact get_tys P hjM

/-- **A specialisation step typechecks**, and keeps names bounded by `m`. -/
theorem specStep_typechecks (args : TeleArg s.teleOf) (hctx : S.Valid Λ)
    (hP : P.Avail S (k + 1)) (hlenk : (P.pick k).2.length = (s.specParams k).length)
    (htc : s.Typechecks Λ) (harity : s.arity = k + 1)
    (hlen : ∀ y ∈ s.fn.paramNames, y.length ≤ m) :
    (P.specStep m k s).Typechecks Λ :=
  Source.specialise_typechecks htc (harity ▸ Nat.lt_succ_self k) (consId_anon _)
    (specStep_srcs_ok hctx hP) (specStep_srcs_match hctx hP)
    (specStep_srcs_inAnonOrder hctx hP) hlen (specStep_srcs_paramNames hctx hP)
    (htc.paramNames_nodup args) ((List.length_map _).trans hlenk)

/-- The type a step produces, at the picked types, is the one the source it specialises
produces there. -/
theorem specStep_ty (htc : s.Typechecks Λ) (harity : s.arity = k + 1) :
    (P.specStep m k s).fn.ty.concretise (P.tys (P.specStep m k s).arity)
      = s.fn.ty.concretise (P.tys s.arity) := by
  show (s.fn.ty.substCons (TyConsId.specSubst k (P.pick k).1.consId)).concretise _ = _
  have hkM : k ≤ (P.specStep m k s).arity := by
    show k ≤ s.arity - 1 + _ + _
    omega
  rw [Source.specTyArgs_concretise (consId_anon _) htc.ty_bounded (harity ▸ Nat.lt_succ_self k),
    specTyArgs_tys (P := P) harity hkM]

/-- **The behaviour of a specialisation step**: a run of the source at the picked types is
reproduced by the source a step specialises it to, on the input values it keeps. -/
theorem specStep_frameStep (hctx : S.Valid Λ) (hP : P.Avail S (k + 1))
    (hlenk : (P.pick k).2.length = (s.specParams k).length)
    (htc : s.Typechecks Λ) (harity : s.arity = k + 1)
    (hlen : ∀ y ∈ s.fn.paramNames, y.length ≤ m)
    {D : TyIdx → List (Val → Asrt.{0})} (b : TeleArg (P.specStep m k s).teleOf)
    (hD : D k = posts (P.pick k).2 b.snd)
    {vals : List Val} {hF hp h' : Heap} {ε : Exit}
    (hvals : vals.length = s.fn.params.length)
    (hpre : HProp hp (ownVals vals (gatherSubvs D s.fn.paramCons)))
    (hdisj : hF ##ₘ hp)
    (hstep : Λ ⊢ ⟨hF ∪ hp | (s.fn.body b.fst (P.tys s.arity)).substs
      s.fn.paramNames (Term.ofVals vals)⟩ ⇓ᵢ ⟨h' | ε⟩) :
    ∃ (vals' : List Val) (hp' : Heap),
      vals'.length = (P.specStep m k s).fn.params.length ∧
      HProp hp' (ownVals vals' (gatherSubvs D (P.specStep m k s).fn.paramCons)) ∧
      hF ##ₘ hp' ∧
      Λ ⊢ ⟨hF ∪ hp' |
          ((P.specStep m k s).fn.body b (P.tys (P.specStep m k s).arity)).substs
            (P.specStep m k s).fn.paramNames (Term.ofVals vals')⟩ ⇓ᵢ ⟨h' | ε⟩ := by
  have hvalid : s.fn.Valid := htc.src_valid
  have hk : k < k + 1 := Nat.lt_succ_self k
  obtain ⟨rs, vs, hw, hrs, hvs⟩ := Source.exists_weave k s.fn.params vals hvals
  have hDlen : (D k).length = (s.fn.params.filter fun p => p.2 == TyConsId.param k).length := by
    rw [hD, length_posts, hlenk]
    rfl
  rw [← hw, FunTempl.paramCons, gatherSubvs_weave k s.fn.params D hDlen] at hpre
  obtain ⟨h₁, h₂, rfl, hdisj12, hh₁, hh₂⟩ :=
    hProp_ownVals_weave s.fn.params rs vs (D k) _ hp hrs hvs hpre
  rw [PFun.disjoint_union_right] at hdisj
  have hparams := specStep_params (P := P) (m := m) hctx hP hvalid harity
  have hsrcs : ((P.pick k).2.map (·.src)).length = (s.specParams k).length :=
    (List.length_map _).trans hlenk
  refine ⟨vs, h₂, ?_, ?_, hdisj.2, ?_⟩
  · rw [hparams, hvs]
    rfl
  · rw [FunTempl.paramCons, hparams]
    exact hh₂
  · rw [hD] at hh₁
    obtain ⟨-, -, hrun⟩ :=
      Source.specialise_frameStep (m := m) (subvs := []) (τ := (P.pick k).1.consId) (harity ▸ hk)
        (htc.ok b.fst) (specStep_srcs_ok hctx hP)
        (specStep_srcs_match hctx hP)
        (specStep_srcs_inAnonOrder hctx hP)
        (Source.selsOk_specSels (harity ▸ hk) hsrcs (specStep_srcs_match hctx hP))
        (specStep_srcs_paramNames hctx hP) hlen (htc.paramNames_nodup b.fst)
        hsrcs b.fst b.snd (P.tys _) (TeleArg.replicate _ Val.unit)
        vs rs ∅ (hF ∪ h₂) h₁ h' ε hvs
        (PFun.disjoint_union_left.mpr ⟨hdisj.1, hdisj12.symm⟩)
        (runs_picks hctx (P.pick k).2 (hP k hk) b.snd _ _ _ _ rs h₁
          (by rw [hrs, hlenk]; rfl) hh₁)
        (by
          rw [hw, specTyArgs_tys harity, PFun.union_assoc, PFun.union_comm hdisj12.symm]
          · exact hstep
          · show k ≤ s.arity - 1 + _ + _
            omega)
    have hnil : (TeleArg.replicate (Source.mergedValArity
        ((P.pick k).2.map (·.src))) Val.unit).toList = [] :=
      List.eq_nil_of_length_eq_zero
        (by rw [TeleArg.toList_length, mergedValArity_picks hctx _ (hP k hk)])
    rw [hnil, List.append_nil, PFun.union_empty, TeleArg.app_fst_snd] at hrun
    exact hrun

end Step

/-! ### The whole fold -/

/-- A source with no type parameter that typechecks has no parameter. -/
theorem params_eq_nil_of_arity_eq_zero {s : Source} (hvalid : s.fn.Valid)
    (harity : s.arity = 0) : s.fn.params = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    obtain ⟨j, hj, -⟩ := hvalid.1 p hp
    omega

/-- The hypotheses of the fold, carried from a source to the source a step specialises it to:
the summaries picked for the type parameters still to be pinned fit the parameters carrying
them, and the parameter names stay bounded by `m`. -/
theorem specStep_fold_hyps {k : ℕ} {s : Source} (hctx : S.Valid Λ) (hP : P.Avail S (k + 1))
    (hlens : ∀ i < k + 1, (P.pick i).2.length = (s.specParams i).length)
    (htc : s.Typechecks Λ) (harity : s.arity = k + 1)
    (hlen : ∀ y ∈ s.fn.paramNames, y.length ≤ m) :
    (∀ i < k, (P.pick i).2.length = ((P.specStep m k s).specParams i).length) ∧
      (P.specStep m k s).arity = k ∧
      (∀ y ∈ (P.specStep m k s).fn.paramNames, y.length ≤ m) := by
  refine ⟨fun i hi => ?_, by rw [specStep_arity hP, harity]; rfl, ?_⟩
  · rw [specStep_specParams hctx hP htc.src_valid harity (Nat.ne_of_lt hi)]
    exact hlens i (by omega)
  · rw [specStep_paramNames hctx hP htc.src_valid harity]
    exact fun y hy => hlen y ((Source.restVars_sublist _ _).subset hy)

/-- **Specialising the first `k` type parameters of a source with `k` type parameters**: the
fully specialised source typechecks, has no parameter, and produces the type the source produces
at the picked types. -/
theorem specFoldFn_spec (hctx : S.Valid Λ) (k : ℕ) (s : Source)
    (a : TeleArg s.teleOf) (b : TeleArg P.summsTele)
    (hP : P.Avail S k) (hlens : ∀ i < k, (P.pick i).2.length = (s.specParams i).length)
    (htc : s.Typechecks Λ) (harity : s.arity = k)
    (hlen : ∀ y ∈ s.fn.paramNames, y.length ≤ m) :
    (Source.mk _ _ (P.specFoldFn m k s).2).Typechecks Λ ∧
      (Source.mk _ _ (P.specFoldFn m k s).2).fn.params = [] ∧
      (Source.mk _ _ (P.specFoldFn m k s).2).fn.ty.concretise
          (P.tys (Source.mk _ _ (P.specFoldFn m k s).2).arity)
        = s.fn.ty.concretise (P.tys s.arity) := by
  induction k generalizing s with
  | zero => exact ⟨htc, params_eq_nil_of_arity_eq_zero htc.src_valid harity, rfl⟩
  | succ k ih =>
    obtain ⟨hlens', harity', hlen'⟩ := specStep_fold_hyps hctx hP hlens htc harity hlen
    obtain ⟨htc', hparams', hty'⟩ := ih (P.specStep m k s)
      (a.app (pinnedArgs k b)) (fun i hi => hP i (by omega))
      hlens'
      (specStep_typechecks a hctx hP (hlens k (Nat.lt_succ_self k)) htc harity hlen)
      harity' hlen'
    exact ⟨htc', hparams', hty'.trans (specStep_ty htc harity)⟩

/-- **The behaviour of the fully specialised source**: a run of a source with `k` type
parameters at the picked types is reproduced, from the empty heap, by the source specialised at
all of them, at the regrouped symbolic values. -/
theorem specFoldFn_frameStep (hctx : S.Valid Λ) (b : TeleArg P.summsTele) :
    ∀ (k : ℕ) (s : Source) (a : TeleArg s.teleOf)
      (D : TyIdx → List (Val → Asrt.{0})),
      P.Avail S k → (∀ i < k, (P.pick i).2.length = (s.specParams i).length) → s.Typechecks Λ →
      s.arity = k → (∀ y ∈ s.fn.paramNames, y.length ≤ m) →
      (∀ j < k, D j = posts (P.pick j).2 (pinnedArgs j b)) →
      ∀ (vals : List Val) (hF hp h' : Heap) (ε : Exit),
      vals.length = s.fn.params.length →
      HProp hp (ownVals vals (gatherSubvs D s.fn.paramCons)) →
      hF ##ₘ hp →
      (Λ ⊢ ⟨hF ∪ hp | (s.fn.body a (P.tys s.arity)).substs
        s.fn.paramNames (Term.ofVals vals)⟩ ⇓ᵢ ⟨h' | ε⟩) →
      Λ ⊢ ⟨hF |
        (Source.mk _ _ (P.specFoldFn m k s).2).fn.body
          (k.rec (fun _ a => a) (fun k fold _ a => fold _ (a.app (pinnedArgs k b))) s.teleOf a :
            TeleArg (P.specTele k s.teleOf))
          (P.tys (Source.mk _ _ (P.specFoldFn m k s).2).arity)⟩ ⇓ᵢ ⟨h' | ε⟩ := by
  intro k
  induction k with
  | zero =>
    intro s a D _ _ htc harity _ _ vals hF hp h' ε hvals hpre _ hstep
    have hparams := params_eq_nil_of_arity_eq_zero htc.src_valid harity
    obtain rfl : vals = [] := List.eq_nil_of_length_eq_zero (by rw [hvals, hparams]; rfl)
    obtain rfl : hp = ∅ := hpre
    rw [FunTempl.paramNames_eq_nil hparams, Expr.substs_nil_left, PFun.union_empty] at hstep
    exact hstep
  | succ k ih =>
    intro s a D hP hlens htc harity hlen hD vals hF hp h' ε hvals hpre hdisj hstep
    obtain ⟨hlens', harity', hlen'⟩ := specStep_fold_hyps hctx hP hlens htc harity hlen
    have hDk : D k = posts (P.pick k).2
        (a.app (pinnedArgs k b) : TeleArg (P.specStep m k s).teleOf).snd := by
      rw [hD k (Nat.lt_succ_self k), TeleArg.snd_append]
    obtain ⟨vals', hp', hvals', hpre', hdisj', hstep'⟩ :=
      specStep_frameStep hctx hP (hlens k (Nat.lt_succ_self k)) htc harity hlen
        (a.app (pinnedArgs k b)) hDk hvals hpre hdisj
        (by rw [TeleArg.fst_append]; exact hstep)
    exact ih (P.specStep m k s) (a.app (pinnedArgs k b)) D (fun i hi => hP i (by omega))
      hlens' (specStep_typechecks a hctx hP (hlens k (Nat.lt_succ_self k)) htc harity hlen)
      harity' hlen' (fun j hj => hD j (by omega)) vals' hF hp' h' ε hvals' hpre' hdisj' hstep'

/-- **A source specialised at all of its type parameters** (`Source.specialiseTypes`)
typechecks, has no parameter, and produces the type the source produces at the picked types. -/
theorem specialiseTypes_spec (hctx : S.Valid Λ) (s : Source)
    (a : TeleArg (s.typedTele P)) (hP : P.Safe S s) (htc : s.Typechecks Λ) :
    (s.specialiseTypes P).Typechecks Λ ∧
      (s.specialiseTypes P).fn.params = [] ∧
      (s.specialiseTypes P).fn.ty.concretise (P.tys (s.specialiseTypes P).arity)
        = s.fn.ty.concretise (P.tys s.arity) :=
  specFoldFn_spec hctx s.arity s a.fst a.snd hP.avail
    hP.length_eq htc rfl
    (fun _ hy => le_maxNameLen hy)

end TypePicks

/-! ## The witness of a summary at a family of picks -/

/-- **The witness program is the body of the fully specialised source**, concretised at the
regrouped symbolic values and at any tuple of (zero) type arguments. -/
theorem Source.witness_eq {S : SummCtx} (s : Source) (P : TypePicks) (hP : P.Safe S s)
    (args : TeleArg (s.typedTele P))
    (types : TyArgs (s.specialiseTypes P).arity) :
    s.witness P args =
      ((s.specialiseTypes P).fn.concretise
        (Source.reindexArgs args) types).body := by
  unfold Source.witness
  dsimp only
  rw [FunTempl.instantiate_nil (TypePicks.specialiseTypes_arity_self s hP) _ types]

namespace Summary

variable {Λ : Library} {S : SummCtx} {ς : Summary} {P : TypePicks}

/-- **The witness of a summary at a family of picks reproduces the run of its source** on any
input values owning what the picks describe. -/
theorem witness_frameStep (hctx : S.Valid Λ) (hP : P.Safe S ς.src)
    (htc : ς.src.Typechecks Λ) (hshape : ς.WellShaped)
    {args : TeleArg (ς.src.typedTele P)}
    {vs : TeleArg (.uniform Val ς.valArity)}
    {hp h' : Heap} {ε : Exit}
    (hpre : HProp hp (ς.pre (args.fst.app vs) (P.subvArgs ς.valArity args.snd)))
    (hstep : Λ ⊢ ⟨hp | ς.expr (args.fst.app vs) (P.tys ς.src.arity)⟩ ⇓ᵢ ⟨h' | ε⟩) :
    Λ ⊢ ⟨∅ | ς.src.witness P args⟩ ⇓ᵢ ⟨h' | ε⟩ := by
  rw [Source.witness_eq _ _ hP _ (P.tys _)]
  rw [Summary.expr_apply] at hstep
  rw [Summary.pre_subvArgs _ hP.2.1 htc.src_valid hshape] at hpre
  simp only [TeleArg.fst_append, TeleArg.snd_append] at hstep hpre
  exact TypePicks.specFoldFn_frameStep hctx args.snd ς.src.arity ς.src args.fst _ hP.avail
    hP.length_eq htc rfl (fun y hy => le_maxNameLen hy) (fun _ _ => rfl)
    vs.toList ∅ hp h' ε
    (by rw [TeleArg.toList_length]; exact hshape.symm) hpre (PFun.disjoint_empty_left hp)
    (by rw [PFun.empty_union]; exact hstep)

/-- **The witness of a summary at a family of picks is a well-typed main program**, at the
result type of its source at the picked types. -/
theorem witness_safeMain (hctx : S.Valid Λ) (hP : P.Safe S ς.src)
    (htc : ς.src.Typechecks Λ)
    (args : TeleArg (ς.src.typedTele P)) :
    SafeMain Λ (ς.src.fn.concretise args.fst (P.tys ς.src.arity)).ty
      (ς.src.witness P args) := by
  obtain ⟨htc', hparams, hty⟩ :=
    TypePicks.specialiseTypes_spec hctx ς.src args hP htc
  set a' := Source.reindexArgs args
  obtain ⟨hsafe, -, -⟩ := htc'.concretise_typechecks a' (P.tys _)
  have hnil : ((ς.src.specialiseTypes P).fn.concretise a' (P.tys _)).params = [] :=
    List.eq_nil_of_length_eq_zero (by rw [FunTempl.length_params_concretise, hparams]; rfl)
  rw [FunImpl.paramNames, hnil, FunTempl.concretise_ty, FunTempl.resTy_apply, hty] at hsafe
  rw [Source.witness_eq _ _ hP _ (P.tys _)]
  show SafeProgram ∅ Λ _ _
  rw [FunTempl.concretise_ty, FunTempl.resTy_apply]
  exact hsafe

end Summary

end RUXt
