import RUXt.Semantics.Summary.Basic
import RUXt.Semantics.Summary.Source.Specialise

/-!
# Validity of a specialised summary

`Summary.specialise` preserves validity (`Summary.specialise_valid`).

The postcondition of a specialised summary reads the postcondition of the summary it
specialises at the input values it keeps with the values the let-bound sources produce woven
in, and at the subvariant arguments it keeps with the postconditions of the supplied summaries
woven in alike (`Summary.specialise_ownedAt`).  The triple of the summary being specialised thus
requires, at the pinned parameters, exactly the resources the supplied summaries describe
(`hProp_ownVals_weave`), which running the supplied sources produces
(`Summary.runs_of_ownAssertions`).
-/

namespace RUXt

open scoped PFun

/-! ## Properties -/

/-- The type arguments of a summary valid at `τ` are exactly the ones for the type
parameters of `τ` followed by its free ones: the two sizes agree. -/
theorem Summary.Valid.arity_add_freeArity {Λ : Library} {ς : Summary} {τ : TyConsId}
    (h : ς.Valid Λ τ) : τ.arity + ς.src.freeArity = ς.src.arity := by
  rw [← h.src_ty.arity_eq]
  exact TyConsId.arity_add_freeArity h.typechecks.ty_bounded

/-! ### The specialised summary -/

namespace Summary

variable {Λ : Library} {ς : Summary} {i : TyIdx} {τ : TyConsId} {ςs : List Summary}

@[simp] theorem specialise_src :
    (ς.specialise i τ ςs).src
      = Source.specialise (maxNameLen (ς.src.fn.paramNames ++ ςs.flatMap fun ς' => ς'.src.fn.paramNames)) ς.src i τ
          ςs := rfl

/-- The postcondition of a specialised summary: the postcondition of `ς` at some list `rs` of
values the let-bound sources produce — the only quantified binder.  The input values `ς` keeps
are the first block of input values, those of the supplied summaries the final one, and the
subvariant arguments alike; `rs` is woven into the kept input values at the pinned parameters,
and the postconditions of the supplied summaries into the kept subvariant arguments. -/
theorem specialise_ownedAt (r : Val)
    (args : TeleArg (ς.specialise i τ ςs).ownedTele)
    (S : SubvArgs.{0} (ς.specialise i τ ςs).valArity) {h : Heap} :
    HProp h ((ς.specialise i τ ςs).ownedAt r args S)
      ↔ ∃ rs : List Val, HProp h (ς.ownedAt r
            (TeleArg.app args.fst.fst
              (TeleArg.ofListPad Val.unit ς.valArity
                (weave Val.unit i
                  (args.snd.splitUniform (ς.valArity - ςs.length)
                    (Source.mergedValArity (ςs.map Summary.src))).1.toList
                  rs ς.src.fn.params)))
            (TeleArg.ofListPad default ς.valArity
              (weave default i
                (S.splitUniform (ς.valArity - ςs.length)
                  (Source.mergedValArity (ςs.map Summary.src))).1.toList
                (ownAssertions ςs args.fst.snd
                  (args.snd.splitUniform (ς.valArity - ςs.length)
                    (Source.mergedValArity (ςs.map Summary.src))).2
                  (S.splitUniform (ς.valArity - ςs.length)
                    (Source.mergedValArity (ςs.map Summary.src))).2)
                ς.src.fn.params))) := by
  rw [Summary.ownedAt]
  unfold Summary.specialise
  simp only [Subvariant.specialise_at, Subvariant.specialiseAt]
  rfl

end Summary

/-! ### Validity of a specialised summary -/

namespace Summary

variable {Λ : Library} {ς : Summary} {i : TyIdx} {τ : TyConsId}
  {C : TyConsId} {ςs : List Summary}

/-- The sources of summaries valid at `τ` satisfy `Source.Ok`. -/
theorem srcs_ok (hςs : ∀ ς' ∈ ςs, ς'.Valid Λ τ) : ∀ s' ∈ ςs.map Summary.src, s'.Ok Λ := by
  intro s' hs'
  obtain ⟨ς', hς', rfl⟩ := List.mem_map.mp hs'
  exact (hςs ς' hς').src_ok

/-- The sources of summaries valid at `τ` produce a constructor matching `τ`. -/
theorem srcs_match (hςs : ∀ ς' ∈ ςs, ς'.Valid Λ τ) :
    ∀ s' ∈ ςs.map Summary.src, s'.fn.ty.Match τ := by
  intro s' hs'
  obtain ⟨ς', hς', rfl⟩ := List.mem_map.mp hs'
  exact (hςs ς' hς').src_ty

/-- The input values of a specialised summary: the ones the summary being specialised keeps,
followed by those of the sources let-bound for the supplied summaries. -/
theorem specialise_valArity (ς : Summary) (i : TyIdx)
    (τ : TyConsId) (ςs : List Summary) :
    (ς.specialise i τ ςs).valArity
      = ς.valArity - ςs.length + Source.mergedValArity (ςs.map Summary.src) := rfl

/-- Specialising a well-shaped summary gives a well-shaped summary: the specialised source has
one parameter per input value the summary keeps, followed by one per input value of a supplied
source. -/
theorem specialise_wellShaped (ς : Summary) (i : TyIdx)
    (τ : TyConsId) (ςs : List Summary) (hς : ς.WellShaped)
    (hlen : ςs.length = (ς.src.specParams i).length) :
    (ς.specialise i τ ςs).WellShaped := by
  show (Source.specialise (maxNameLen (ς.src.fn.paramNames ++ ςs.flatMap fun ς' => ς'.src.fn.paramNames)) ς.src i τ
    ςs).fn.params.length = _
  rw [Source.specialise_params (fun _ => Expr.val Val.unit) ((List.length_map _).trans hlen),
    List.length_append,
    List.length_map, Expr.bindSourcesAux_params_length, specialise_valArity]
  have hsplit := Source.length_restParams_add_specParams ς.src i
  have hw : ς.src.fn.params.length = ς.valArity := hς
  omega

/-- The supplied summaries run their sources one after the other on the input values the
specialised source hands to them: the resources their postconditions describe, at the values
`rs` their sources are claimed to produce — one per summary — are exactly the ones
produced by running those sources to those very values, each input value owning what the
subvariant argument at its position describes.

The sources are run at the types `T₀` of the specialised source: the shared ones are the block
at `A`, and the free ones sit at `B + D`, after the `D` free ones of the summaries already
visited. -/
theorem runs_of_ownAssertions {M : ℕ} (T₀ : TyArgs M) (A B : ℕ) :
    ∀ (ςs : List Summary) (L D : ℕ)
      (syms : TeleArg (Source.mergedTeleOf (ςs.map Summary.src)))
      (bs : TeleArg (Tele.uniform Val (Source.mergedValArity (ςs.map Summary.src))))
      (subvs : SubvArgs.{0} (Source.mergedValArity (ςs.map Summary.src)))
      (rs : List Val) (h : Heap),
      (∀ ς' ∈ ςs, ς'.Valid Λ τ) →
      ςs.length ≤ L → rs.length = ςs.length →
      HProp h (ownVals rs (ownAssertions ςs syms bs subvs)) →
      ∃ g, Source.Runs Λ T₀ (ςs.map Summary.src)
        (List.replicate L ((List.range τ.arity).map (A + ·))) (B + D) syms bs subvs.toList
        rs g h := by
  intro ςs
  induction ςs with
  | nil =>
    intro L D syms bs subvs rs h _ _ hrs hprop
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp hrs
    obtain rfl : h = ∅ := hprop
    exact ⟨∅, Source.runs_nil.mpr ⟨rfl, rfl, rfl⟩⟩
  | cons ς₀ ςs ih =>
    intro L D syms bs subvs rs h hvalid hL hrs hprop
    obtain _ | ⟨r₀, rs⟩ := rs; · simp at hrs
    have hς₀ : ς₀.Valid Λ τ := hvalid ς₀ List.mem_cons_self
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hL; omega⟩
    -- Split the resources of the head summary from those of the remaining ones.
    rw [ownAssertions_cons, ownVals_cons, List.headD_cons, List.tail_cons] at hprop
    obtain ⟨h₁, h₂, rfl, hdisj12, hhead, htail⟩ := hprop
    set vs := (TeleArg.splitUniform ς₀.src.fn.params.length
        (Source.mergedValArity (ςs.map Summary.src)) bs).1 with hvs
    set svs := (TeleArg.splitUniform ς₀.src.fn.params.length
        (Source.mergedValArity (ςs.map Summary.src)) subvs).1 with hsvs
    -- The head source is run at the types the source construction runs it at.
    obtain ⟨g₁, hpre₁, -, ⟨⟩, hstep₁⟩ :=
      hς₀.triple_apply
        (TeleArg.app syms.fst (vs.reindex Val.unit _root_.id ς₀.valArity))
        (ς₀.src.tyArgs ((List.range τ.arity).map (A + ·)) (B + D) T₀) _ r₀ h₁
        (by rw [Summary.post_apply]; exact hhead)
    rw [Summary.pre_apply] at hpre₁
    rw [Summary.expr_apply] at hstep₁
    have hw : ς₀.src.fn.params.length = ς₀.valArity := hς₀.wellShaped
    simp only [TeleArg.fst_append, TeleArg.snd_append,
      TeleArg.toList_reindex_id Val.unit vs hw,
      TeleArg.toList_reindex_id (default : Val → Asrt.{0}) svs hw] at hpre₁ hstep₁
    have htake := ownVals_take vs.toList subvs.toList
    rw [TeleArg.toList_length] at htake
    rw [hsvs, TeleArg.toList_splitUniform_left ς₀.src.fn.params.length
      (Source.mergedValArity (ςs.map Summary.src)) subvs, htake] at hpre₁
    obtain ⟨g₂, hruns₂⟩ :=
      ih L (D + ς₀.src.freeArity) syms.snd
        (TeleArg.splitUniform ς₀.src.fn.params.length
          (Source.mergedValArity (ςs.map Summary.src)) bs).2
        (TeleArg.splitUniform ς₀.src.fn.params.length
          (Source.mergedValArity (ςs.map Summary.src)) subvs).2
        rs h₂
        (fun ς' hς' => hvalid ς' (List.mem_cons_of_mem _ hς'))
        (by simpa using hL) (by simpa using hrs) htail
    rw [← Nat.add_assoc, TeleArg.toList_splitUniform_right] at hruns₂
    refine ⟨g₁ ∪ g₂, Source.runs_cons.mpr
      ⟨r₀, _, g₁, g₂, h₁, h₂, rfl, rfl, rfl, hdisj12,
        ?_, ?_, ?_⟩⟩
    · exact hpre₁
    · simpa only [List.replicate_succ, List.headD_cons] using hstep₁
    · simpa only [List.replicate_succ, List.headD_cons, List.tail_cons] using hruns₂

/-- The state `[lok : owned]` is reachable from the source of a specialised summary: the
supplied sources are run first, on the resources their own input values require, and produce
exactly the resources the triple of the summary being specialised requires at the parameters
they are let-bound to. -/
theorem specialise_reachable (hi : i < ς.src.arity) (hτ : τ.anon = τ)
    (hς : ς.Valid Λ C) (hςs : ∀ ς' ∈ ςs, ς'.Valid Λ τ)
    (hord : ∀ ς' ∈ ςs, ς'.src.fn.ty.InAnonOrder)
    (hlen : ςs.length = (ς.src.specParams i).length) :
    (ς.specialise i τ ςs).Reachable Λ
      (ς.src.fn.ty.substCons (TyConsId.specSubst i τ)) .lok := by
  -- The parameters of the supplied sources are freshened away from every name in sight.
  have hsrclen : ∀ ς' ∈ ςs, ∀ y ∈ ς'.src.fn.paramNames,
      y.length ≤ maxNameLen (ς.src.fn.paramNames ++ ςs.flatMap fun ς' => ς'.src.fn.paramNames) :=
    fun ς' hς' _ hy =>
      le_maxNameLen (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ς', hς', hy⟩))
  have hvarlen : ∀ y ∈ ς.src.fn.paramNames,
      y.length ≤ maxNameLen (ς.src.fn.paramNames ++ ςs.flatMap fun ς' => ς'.src.fn.paramNames) :=
    fun _ hy => le_maxNameLen (List.mem_append_left _ hy)
  have hdup : ς.src.fn.paramNames.Nodup := hς.src_ok.paramNames_nodup
  have hok := srcs_ok hςs
  have hmatch := srcs_match hςs
  have hord' : ∀ s' ∈ ςs.map Summary.src, s'.fn.ty.InAnonOrder := List.forall_mem_map.mpr hord
  have hsrclen' : ∀ s' ∈ ςs.map Summary.src, ∀ y ∈ s'.fn.paramNames,
      y.length ≤ maxNameLen (ς.src.fn.paramNames ++ ςs.flatMap fun ς' => ς'.src.fn.paramNames) :=
    List.forall_mem_map.mpr hsrclen
  have hlen' : (ςs.map Summary.src).length = (ς.src.specParams i).length :=
    (List.length_map _).trans hlen
  have hsel := Source.selsOk_specSels (s := ς.src) (i := i) hi hlen' hmatch
  refine ⟨TyConsId.Match.refl _,
    Source.specialise_typechecks hς.typechecks hi hτ hok hmatch hord' hvarlen hsrclen' hdup hlen', ?_⟩
  refine uxFrameTriple_triple_iff.mpr fun args T S r h' hpost => ?_
  rw [Summary.post_apply, Summary.specialise_ownedAt] at hpost
  -- The values the let-bound sources produce: the ones the postcondition quantifies.
  obtain ⟨rs₀, hpost⟩ := hpost
  -- Only the first `ςs.length` of them are read: take exactly those.
  set rs : List Val := (List.range ςs.length).map (rs₀.getD · .unit) with hrsdef
  have hrsl : rs.length = ςs.length := by simp [hrsdef]
  rw [weave_congr_rs i ς.src.fn.params _ rs₀ rs (fun k hk => by
    have hk' : k < ςs.length := by rw [hlen]; exact hk
    simp [hrsdef, List.getD_eq_getElem?_getD, hk'])] at hpost
  -- The input values of the specialised summary, and its subvariant arguments alike: the ones
  -- the summary being specialised keeps first, then those of the supplied summaries.
  set K : ℕ := ς.valArity - ςs.length with hK
  have hKrest : K = (ς.src.restParams i).length := by
    have hsplit := Source.length_restParams_add_specParams ς.src i
    have hw : ς.src.fn.params.length = ς.valArity := hς.wellShaped
    omega
  set vs : List Val := (args.snd.splitUniform K
    (Source.mergedValArity (ςs.map Summary.src))).1.toList with hvs
  set bs' : TeleArg (Tele.uniform Val (Source.mergedValArity (ςs.map Summary.src))) :=
    (args.snd.splitUniform K (Source.mergedValArity (ςs.map Summary.src))).2 with hbs'def
  have hargs : args.snd.toList = vs ++ bs'.toList :=
    (splitUniform_toList K _ args.snd).symm
  set ss : List (Val → Asrt.{0}) := (S.splitUniform K
    (Source.mergedValArity (ςs.map Summary.src))).1.toList with hss
  set subvs : SubvArgs.{0} (Source.mergedValArity (ςs.map Summary.src)) :=
    (S.splitUniform K (Source.mergedValArity (ςs.map Summary.src))).2 with hsubvs
  -- The postconditions of the supplied summaries, describing the values their sources produce.
  set os : List (Val → Asrt.{0}) := ownAssertions ςs args.fst.snd bs' subvs with hosdef
  -- The lengths of the lists involved.
  have hrslen : rs.length
      = (ς.src.fn.params.filter fun p => p.2 == TyConsId.param i).length := by
    rw [hrsl, hlen]
    rfl
  have hvslen : vs.length
      = (ς.src.fn.params.filter fun p => p.2 != TyConsId.param i).length := by
    rw [hvs, TeleArg.toList_length, hKrest]
    rfl
  have hosl : os.length = ςs.length := by rw [hosdef, length_ownAssertions]
  have hvalslen : (weave Val.unit i vs rs ς.src.fn.params).length = ς.valArity :=
    (length_weave i vs rs ς.src.fn.params).trans hς.wellShaped
  have hsubvslen : (weave default i ss os ς.src.fn.params).length = ς.valArity :=
    (length_weave i ss os ς.src.fn.params).trans hς.wellShaped
  -- Run the summary being specialised backwards from its postcondition.
  obtain ⟨hp, hpprop, -, ⟨⟩, hpstep⟩ := hς.triple_apply _ (ς.src.specTyArgs i τ T) _ r h'
    (by rw [Summary.post_apply]; exact hpost)
  rw [Summary.pre_apply] at hpprop
  rw [Summary.expr_apply] at hpstep
  simp only [TeleArg.fst_append, TeleArg.snd_append, TeleArg.toList_ofListPad _ hvalslen,
    TeleArg.toList_ofListPad _ hsubvslen] at hpprop hpstep
  -- Split the resources into the ones the let-bound sources produce and the ones kept.
  obtain ⟨hP, hF, rfl, hdisjPF, hpin, hrest⟩ :=
    hProp_ownVals_weave ς.src.fn.params rs vs os ss hp hrslen hvslen hpprop
  -- Run the supplied sources.
  obtain ⟨g, hruns⟩ :=
    runs_of_ownAssertions T i (ς.src.arity - 1 + τ.arity)
      ςs (ς.src.specParams i).length 0 args.fst.snd bs' subvs rs hP
      hςs (le_of_eq hlen) hrsl hpin
  rw [Nat.add_zero, ← TyConsId.params_shiftTo] at hruns
  rw [PFun.union_comm hdisjPF] at hpstep
  obtain ⟨hpre, hdisjg, hchain⟩ :=
    Source.specialise_frameStep (Λ := Λ) hi hς.src_ok hok hmatch hord' hsel hsrclen' hvarlen hdup
      hlen' args.fst.fst args.fst.snd T bs' vs rs g hF hP h' (Exit.ok r)
      hvslen hdisjPF.symm hruns hpstep
  refine ⟨hF ∪ g, ?_, Exit.ok r, rfl, ?_⟩
  · -- The kept input values own what the kept subvariant arguments describe, and the input
    -- values of the supplied sources what the remaining ones describe.
    rw [Summary.pre_apply, hargs]
    have hvsl : vs.length = K := by rw [hvs, TeleArg.toList_length]
    have htake := ownVals_take vs S.toList
    rw [hvsl, ← TeleArg.toList_splitUniform_left K _ S, ← hss] at htake
    refine (hProp_ownVals_append vs bs'.toList S.toList).mpr ⟨hF, g, rfl, hdisjg, ?_, ?_⟩
    · rw [← htake]; exact hrest
    · rw [hvsl, ← TeleArg.toList_splitUniform_right K _ S]; exact hpre
  · rw [Summary.expr_apply, hargs]
    simpa only [TeleArg.app_fst_snd] using hchain

/-- **Specialisation preserves validity**: the specialised summary is a valid inhabitant of
the specialised type constructor, for a pinned type constructor `τ` in anonymous form. -/
theorem specialise_valid (hi : i < ς.src.arity) (hτ : τ.anon = τ) (hς : ς.Valid Λ C)
    (hςs : ∀ ς' ∈ ςs, ς'.Valid Λ τ) (hord : ∀ ς' ∈ ςs, ς'.src.fn.ty.InAnonOrder)
    (hlen : ςs.length = (ς.src.specParams i).length) :
    (ς.specialise i τ ςs).Valid Λ
      (ς.src.fn.ty.substCons (TyConsId.specSubst i τ)) :=
  ⟨specialise_reachable hi hτ hς hςs hord hlen,
    ⟨TeleArg.app hς.nonempty.some (Source.nonempty_mergedTeleOf fun s hs => by
      obtain ⟨ς', hς', rfl⟩ := List.mem_map.mp hs
      exact (hςs ς' hς').nonempty).some⟩,
    specialise_wellShaped ς i τ ςs hς.wellShaped hlen⟩

end Summary

end RUXt
