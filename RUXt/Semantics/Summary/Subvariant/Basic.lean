import RUXt.Model.Summary.Basic
import RUXt.Semantics.Logic.Poly

/-!
# Well-shaped summaries

Summaries whose source has one parameter per input value (`Summary.WellShaped`).
-/

namespace RUXt

/-! ## Summaries with one parameter per input value -/

/-- The source of a summary has one parameter per input value of its postcondition. -/
def Summary.WellShaped (ς : Summary) : Prop :=
  ς.src.fn.params.length = ς.valArity

namespace Summary

/-- A summary built with `Summary.of` is well-shaped. -/
theorem wellShaped_of (src : Source) (F) : (Summary.of src F).WellShaped := rfl

end Summary

end RUXt
