import LinearRunLimit
import Bonus
import Result
import Case22
import ExactLimit
import RankLimit
import Sharp
import Factor
import Radius

/-!
# Counterexamples to Conjecture 5 of Kittipassorn and Suriya
C. T. Terrapin

All statements in this file concern colorings of the whole integer plane.
The exclusion of seven radii below is not a lower bound at those radii.
The finite obstruction for a specific projection is a separate C++ computation.
-/
namespace Diagonal

/-- Palette improvement of the two explicit constructions combined. -/
def improvement (k : ℤ) : ℤ :=
  k/6 - (k+4)/8 + if k%24 = 22 then 1 else 0

theorem uniform_bound {k : ℤ} (hk : 8 ≤ k) (he : 2 ∣ k) :
    ∃ C : ℕ, Packs k C ∧ conjectured k - (C : ℤ) = improvement k := by
  by_cases hj : k%24 = 22
  · let s := k/24 + 1
    have hs : 1 ≤ s := by unfold s; omega
    have heq : 24*s - 2 = k := by unfold s; omega
    have h := Rank.bonus hs
    rw [heq] at h
    obtain ⟨C,hP,hC⟩ := h
    refine ⟨C,hP,?_⟩
    unfold improvement
    rw [if_pos hj,hC]
    omega
  obtain ⟨C,hP,hC⟩ := Rank.ranked hk he
  exact ⟨C,hP,by rw [improvement,if_neg hj,add_zero]; exact hC⟩

#print axioms uniform_bound

theorem below_conjecture {k : ℤ} (hk : 8 ≤ k) (he : 2 ∣ k)
    (hex : k ∉ ([8,10,12,14,16,20,28] : List ℤ)) :
    ∃ C : ℕ, Packs k C ∧ (C : ℤ) < conjectured k := by
  by_cases large : 30 ≤ k
  · obtain ⟨C,hC,hlt,_⟩ := Rank.all_even large he
    exact ⟨C,hC,hlt⟩
  by_cases hx : k = 22
  · subst k
    exact ⟨403,Rank.case22.1,by rw [Rank.case22.2]; decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
  exact Rank.early (by omega)

#print axioms below_conjecture
#print axioms Rank.exact_limit
#print axioms Rank.ranked
#print axioms Rank.case22
#print axioms Rank.bonus
#print axioms Rank.run_limit

end Diagonal
