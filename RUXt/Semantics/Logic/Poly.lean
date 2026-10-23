import RUXt.Semantics.Logic.Basic

/-!
# Subvariant arguments and the triples parametric on them

Properties of tuples of subvariant arguments, the poly program and triple builders, and the
under-approximate semantics of a triple parametric on subvariant arguments read at every tuple
of symbolic values and of subvariant arguments (`uxTriple_poly`).
-/

namespace RUXt

universe u v

/-! ## Properties

### Tuples of subvariant arguments -/

namespace SubvArgs

variable {m n : ℕ}

/-- Transport a tuple along an equality of arities. -/
def transport (h : m = n) (S : SubvArgs.{u} m) : SubvArgs.{u} n := h ▸ S

@[simp] theorem toList_transport (h : m = n) (S : SubvArgs.{u} m) :
    (transport h S).toList = S.toList := TeleArg.toList_transport h S

end SubvArgs

/-! ### Triples parametric on subvariant arguments -/

/-- The expression a poly program runs at a tuple of symbolic values and a tuple of subvariant
arguments. -/
def PolyExpr.at {n : ℕ} {tt : Tele.{u}} (e : PolyExpr n tt) (args : TeleArg tt)
    (S : SubvArgs.{u} n) : Expr :=
  e ((TeleArg.uliftArg args).app S)

/-- The triple parametric on `n` subvariant arguments assembled from ordinary functions of the
symbolic values and of the subvariant arguments. -/
def polyTriple {n : ℕ} {tt : Tele.{u}} (P : TeleArg tt → SubvArgs.{u} n → Asrt.{u})
    (e : TeleArg tt → SubvArgs.{u} n → Expr) (ε : LExit)
    (Q : Val → TeleArg tt → SubvArgs.{u} n → Asrt.{u}) : SymTriple (polyTele.{u} n tt) :=
  ⟨polyAsrt P, polyExpr e, ε, fun r => polyAsrt (Q r)⟩

/-- The assertion a poly assertion built from an ordinary function gives at a tuple of
symbolic values and a tuple of subvariant arguments. -/
@[simp] theorem polyAsrt_at {n : ℕ} {tt : Tele.{u}}
    (F : TeleArg tt → SubvArgs.{u} n → Asrt.{u}) (args : TeleArg tt) (S : SubvArgs.{u} n) :
    (polyAsrt F).at args S = F args S := by
  rw [PolyAsrt.at, polyAsrt, TeleArg.fst_append,
    TeleArg.snd_append, TeleArg.ulower_uliftArg]

/-- A poly assertion built from an ordinary function, applied to a tuple of the poly
telescope: the symbolic values and the subvariant arguments are read off that tuple. -/
@[simp] theorem polyAsrt_apply {n : ℕ} {tt : Tele.{u}}
    (F : TeleArg tt → SubvArgs.{u} n → Asrt.{u}) (a : TeleArg (polyTele.{u} n tt)) :
    polyAsrt F a = F a.fst.ulower a.snd :=
  rfl

/-- The program a poly program built from an ordinary function runs at a tuple of symbolic
values and a tuple of subvariant arguments. -/
@[simp] theorem polyExpr_at {n : ℕ} {tt : Tele.{u}}
    (e : TeleArg tt → SubvArgs.{u} n → Expr) (args : TeleArg tt) (S : SubvArgs.{u} n) :
    (polyExpr e).at args S = e args S := by
  rw [PolyExpr.at, polyExpr, TeleArg.fst_append, TeleArg.snd_append,
    TeleArg.ulower_uliftArg]

/-- Every argument tuple of a poly telescope is a tuple of symbolic values followed by a
tuple of subvariant arguments. -/
@[simp] theorem polyTele_arg_eq {n : ℕ} {tt : Tele.{u}} (a : TeleArg (polyTele.{u} n tt)) :
    (TeleArg.uliftArg a.fst.ulower).app a.snd = a := by
  rw [TeleArg.uliftArg_ulower, TeleArg.app_fst_snd]

/-- The under-approximate semantics of a triple parametric on subvariant arguments holds exactly
when it holds at every tuple of symbolic values and every tuple of subvariant arguments. -/
theorem uxTriple_poly {n : ℕ} {tt : Tele.{u}}
    {step : Library → Heap → Expr → Heap → Exit → Prop} {Λ : Library}
    {T : SymTriple.{u} (polyTele.{u} n tt)} :
    UXTriple step Λ T ↔
      ∀ (args : TeleArg tt) (S : SubvArgs.{u} n) (v : Val) (h' : Heap),
        HProp h' (PolyAsrt.at (T.2.2.2 v) args S) →
          ∃ h, HProp h (PolyAsrt.at T.1 args S) ∧
            ∃ εₛ, T.2.2.1.toExit v = some εₛ ∧ step Λ h (PolyExpr.at T.2.1 args S) h' εₛ := by
  obtain ⟨P, e, ε, Q⟩ := T
  constructor
  · intro h args S v h' hQ
    exact h ((TeleArg.uliftArg args).app S) v h' hQ
  · intro h a v h' hQ
    rw [← polyTele_arg_eq a] at hQ ⊢
    exact h a.fst.ulower a.snd v h' hQ

/-- The under-approximate semantics of a triple parametric on subvariant arguments assembled
from ordinary functions. -/
theorem uxTriple_polyTriple {n : ℕ} {tt : Tele.{u}}
    {step : Library → Heap → Expr → Heap → Exit → Prop} {Λ : Library}
    {P : TeleArg tt → SubvArgs.{u} n → Asrt.{u}} {e : TeleArg tt → SubvArgs.{u} n → Expr}
    {ε : LExit} {Q : Val → TeleArg tt → SubvArgs.{u} n → Asrt.{u}} :
    UXTriple step Λ (polyTriple P e ε Q) ↔
      ∀ (args : TeleArg tt) (S : SubvArgs.{u} n) (v : Val) (h' : Heap),
        HProp h' (Q v args S) →
          ∃ h, HProp h (P args S) ∧
            ∃ εₛ, ε.toExit v = some εₛ ∧ step Λ h (e args S) h' εₛ := by
  rw [uxTriple_poly]
  simp only [polyTriple, polyAsrt_at, polyExpr_at]

end RUXt
