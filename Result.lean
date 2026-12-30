import Rank
import Mathlib.Tactic.IntervalCases

/-!
# Main packing result
The amount saved in the palette is k/24 up to bounded rounding.
The high colors are assigned by rank in the complement of the low set.
-/
namespace Diagonal.Rank

def saving (k : ℤ) := k/6 - (k+4)/8


theorem ranked {k : ℤ} (hk : 8 ≤ k) (he : 2 ∣ k) :
    ∃ C : ℕ, Packs k C ∧ conjectured k - (C : ℤ) = saving k := by
  obtain ⟨a,rfl⟩ := he
  let h := a/2
  let b := a/3
  have hh : 1 ≤ h := by unfold h; omega
  have hb : h ≤ 2*b := by
    by_cases ha : 8 ≤ a
    · unfold b h; omega
    have hl : 4 ≤ a := by omega
    have hu : a ≤ 7 := by omega
    unfold b h
    interval_cases a <;> decide
  have B : a ≤ h*a+b := by nlinarith
  have diff : a*(3*h+1) - 3*(h*a+b) = a-3*b := by ring
  have eq : (2*a+1-h)*(2*a+1)+2*(h*a+b) = (2*a+1)^2+(2*b-h) := by ring
  have lo : 0 ≤ a-3*b := by unfold b; omega
  have hi : a-3*b ≤ 2 := by unfold b; omega
  obtain ⟨C,hP,hC⟩ := packing (a:=a) (D:=2*a+1-h) (R:=3*h+1) (B:=h*a+b) (n:=3)
    (by omega) (by omega) (by omega) (by unfold h; omega) (by omega) (by decide)
    (by linarith) (by linarith) (by linarith)
  rw [diff, abs_of_nonneg lo, eq, add_sub_cancel_left] at hC
  have e : 3*(2*a)^2+7*(2*a)+8 = 4*(C:ℤ) + 4*h - 2*a + 4*((2*b-h)/2) := by linarith
  refine ⟨C,hP,?_⟩
  unfold conjectured saving
  rw [e]
  have raw : (4*(C:ℤ) + 4*h - 2*a + 4*((2*b-h)/2) + 3) / 4 =
       (C:ℤ) + (2*b-h)/2 := by
    have hh' : 2*h ≤ a ∧ a < 2*h+2 := by unfold h; omega
    omega
  rw [raw,add_sub_cancel_left]
  clear * - a
  unfold b h
  have e1 : 2*a/6 = a/3 := by omega
  have e2 : (2*a+4)/8 = (a/2+1)/2 := by omega
  rw [e1,e2]
  omega

theorem all_even {k : ℤ} (hk : 30 ≤ k) (he : 2 ∣ k) :
    ∃ C : ℕ, Packs k C ∧ (C:ℤ) < conjectured k ∧
      k - 28 ≤ 24*(conjectured k - (C:ℤ)) := by
  obtain ⟨C,hP,hC⟩ := ranked (by omega : 8 ≤ k) he
  unfold saving at hC
  obtain ⟨a,rfl⟩ := he
  exact ⟨C,hP,by omega,by omega⟩

theorem case18 : Packs 18 276 ∧ conjectured 18 = 277 := by
  obtain ⟨C,hP,hC⟩ := ranked (k:=18) (by decide) (by decide)
  have h : conjectured 18 = 277 := by decide
  have s : saving 18 = 1 := by decide
  have : C = 276 := by omega
  exact ⟨this ▸ hP,h⟩

theorem early {k : ℤ} (hk : k = 18 ∨ k = 24 ∨ k = 26) :
    ∃ C : ℕ, Packs k C ∧ (C:ℤ) < conjectured k := by
  obtain ⟨C,hP,hC⟩ := ranked (by omega : 8 ≤ k) (by omega)
  have hs : saving k = 1 := by rcases hk with rfl|rfl|rfl <;> decide
  exact ⟨C,hP,by omega⟩

theorem progression {s : ℤ} (hs : 1 ≤ s) :
    ∃ C : ℕ, Packs (24*s) C ∧ conjectured (24*s) - (C:ℤ) = s := by
  obtain ⟨C,hP,hC⟩ := ranked (by omega : 8 ≤ 24*s) (by omega)
  unfold saving at hC
  exact ⟨C,hP,by omega⟩

end Diagonal.Rank

#print axioms Diagonal.Rank.ranked
#print axioms Diagonal.Rank.all_even
#print axioms Diagonal.Rank.early
#print axioms Diagonal.Rank.case18
#print axioms Diagonal.Rank.progression
