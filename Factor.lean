import Extended
import Density

/-! A separate density-one result using only the alternating construction. -/
open Filter Topology

namespace Diagonal.Alternating

def improved (h : ℕ) : Prop :=
  ∃ C : ℕ, Packs (2*(h:ℤ)) C ∧ (C:ℤ) < conjectured (2*(h:ℤ))

open scoped Classical in
theorem exceptions :
    Tendsto (fun n : ℕ => (((Finset.range n).filter (fun h => ¬ improved h)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  apply density_zero_exceptions
  intro g d hg hd ho
  have hod : Odd (d:ℤ) := by
    obtain ⟨v,rfl⟩ := ho
    exact ⟨v,by push_cast; ring⟩
  obtain ⟨C,_,_,hc,hh,_⟩ := odd_factor (g:=(g:ℤ)) (by omega) (by omega) hod
  unfold improved
  rw [Nat.cast_mul, ← mul_assoc]
  exact ⟨C,hc,hh⟩

end Diagonal.Alternating

#print axioms Diagonal.Alternating.exceptions
