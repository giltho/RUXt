import RUXt.Model.Refute
import RUXt.Semantics.Logic.Poly
import RUXt.Semantics.Summary.Subvariant.Basic

/-!
# The semantic solver

The solver `semSolver` answering model queries by satisfiability of the instance (`Sat`) and
simplification queries by logical equivalence (`HEquiv`) at every tuple of symbolic values,
and the answers it gives on the assertions `Subvariant.symAsrt`.
-/

namespace RUXt

universe u

/-! ## The semantic solver -/

/-- The solver answering queries by the semantics of assertions: a symbolic assertion holds
at a tuple of symbolic values when the assertion it
yields there is satisfiable, and two symbolic assertions simplify to one another when the
assertions they yield are logically equivalent at every tuple of symbolic values. -/
def semSolver : Solver where
  Model A args := Sat (A args)
  Simplify A B := ∀ args, A args ⊣⊢ B args

/-- The semantic solver accepts a symbolic assertion over the symbolic values of a small
telescope at a tuple of them exactly when the assertion it yields there is satisfiable. -/
@[simp] theorem semSolver_model_symAsrt {tt : Tele.{0}} {F : TeleArg tt → Asrt.{0}}
    {args : TeleArg (symTele tt)} :
    semSolver.Model (symAsrt F) args ↔ Sat (F args.ulower) :=
  Iff.rfl

@[simp] theorem semSolver_simplify {tt : Tele.{1}} {A B : SymAsrt.{0} tt} :
    semSolver.Simplify A B ↔ ∀ args, A args ⊣⊢ B args :=
  Iff.rfl

/-- The tuples the semantic solver accepts a subvariant at, once its type parameters are fixed,
are the symbolic values of the subvariant followed by those of the picked summaries at which it
is satisfiable for some result value and some input values: the subvariant is read at the
former and at the subvariant arguments the picks supply at the latter; the result value and the
input values are existentially bound by the query. -/
@[simp] theorem Subvariant.semSolver_model_symAsrt {Φ : Subvariant} {P : TypePicks}
    {args : TeleArg (symTele (Φ.teleOf.app P.summsTele))} :
    semSolver.Model (Φ.symAsrt P) args ↔
      ∃ (r : Val) (vs : TeleArg (.uniform Val Φ.valArity)),
        Sat ((Φ.asrt r).at (args.ulower.fst.app vs) (P.subvArgs Φ.valArity args.ulower.snd)) := by
  rw [Subvariant.symAsrt, RUXt.semSolver_model_symAsrt]
  show (∃ h, HProp h (Asrt.ex _)) ↔ _
  simp only [hProp_ex, Sat]
  constructor
  · rintro ⟨h, r, vs, hh⟩
    exact ⟨r, vs, h, hh⟩
  · rintro ⟨r, vs, h, hh⟩
    exact ⟨h, r, vs, hh⟩

end RUXt
