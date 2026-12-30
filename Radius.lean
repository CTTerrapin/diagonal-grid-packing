import Universal
import Mathlib.Tactic.IntervalCases

/-! Palette bounds with rounded parameters for the diagonal grid. -/
namespace Diagonal.Universal


private theorem param {a n h b : ℤ}
    (ha : 15 ≤ a) (nh : 5 ≤ n) (hn : n ≤ 7) (ho : n % 2 = 1)
    (hh : 1 ≤ h) (hl : (n+1)*h ≤ 2*a) (hb : h ≤ 2*b)
    (bl : n*b ≤ a) (bu : a < n*b + n) :
    ∃ C : ℕ, Packs (2*a) C ∧
      4*(C : ℤ) = 3*(2*a+1)^2+(2*a+1)+4-(4*h+2*(n-3)*b-2*a) := by
  have B : a ≤ h*a+b := by nlinarith
  have diff : a*(n*h+1) - n*(h*a+b) = a-n*b := by ring
  have eq : (2*a+1-h)*(2*a+1)+2*(h*a+b) = (2*a+1)*(2*a+1)+(2*b-h) := by ring
  have parity : (n*h+1)%2 = (2*a+1-h)%2 := by
    rcases (show n = 5 ∨ n = 7 by omega) with rfl | rfl <;> omega
  obtain ⟨C,hP,hC⟩ := packing (a:=a) (D:=2*a+1-h) (R:=n*h+1) (B:=h*a+b) (n:=n)
    (by omega) (by nlinarith) (by omega) (by linarith) parity ho
    (by linarith) (by linarith) (by linarith)
  rw [diff, abs_of_nonneg (by linarith : 0 ≤ a-n*b), eq] at hC
  exact ⟨C,hP,by linarith⟩

theorem five (a : ℤ) (ha : 15 ≤ a) :
    ∃ C : ℕ, Packs (2*a) C ∧
      conjectured (2*a) - (C:ℤ) = a/3 + a/5 - a/2 := by
  obtain ⟨C,hP,hC⟩ := param (n:=5) (h:=a/3) (b:=a/5) ha
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e : 3*(2*a)^2+7*(2*a)+8 = 4*(C:ℤ) + 4*(a/3)+4*(a/5)-2*a := by linarith
  exact ⟨C,hP,by unfold conjectured; rw [e]; omega⟩

theorem seven (a : ℤ) (ha : 21 ≤ a) :
    ∃ C : ℕ, Packs (2*a) C ∧
      conjectured (2*a) - (C:ℤ) = a/4 + 2*(a/7) - a/2 := by
  obtain ⟨C,hP,hC⟩ := param (a:=a) (n:=7) (h:=a/4) (b:=a/7) (by omega)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e : 3*(2*a)^2+7*(2*a)+8 = 4*(C:ℤ) + 4*(a/4)+8*(a/7)-2*a := by linarith
  exact ⟨C,hP,by unfold conjectured; rw [e]; omega⟩

theorem all_even {k : ℤ} (hk : 78 ≤ k) (he : 2 ∣ k) :
    ∃ C : ℕ, Packs k C ∧ (C : ℤ) < conjectured k ∧
      k - 138 ≤ 56*(conjectured k - (C : ℤ)) := by
  obtain ⟨a,rfl⟩ := he
  obtain ⟨C,hP,hC⟩ := seven a (by omega)
  have lin : 2*a - 138 ≤ 56*(conjectured (2*a) - (C : ℤ)) := by omega
  by_cases done : (C:ℤ) < conjectured (2*a)
  · exact ⟨C,hP,done,lin⟩
  obtain ⟨D,hQ,hD⟩ := five a (by omega)
  have hx : 39 ≤ a ∧ a ≤ 69 := by omega
  have pos : 0 < a/3 + a/5 - a/2 ∨ 0 < a/4 + 2*(a/7) - a/2 := by
    clear * - hx
    obtain ⟨hl,hu⟩ := hx
    interval_cases a <;> decide
  exact ⟨D,hQ,by omega,by omega⟩

/-- The complete short list below 78 given by the two formulas. -/
theorem smaller {k : ℤ} (hk : k ∈ ([30,42,50,54,56,58,60,62,66,70,72,74] : List ℤ)) :
    ∃ C : ℕ, Packs k C ∧ (C : ℤ) < conjectured k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have key : ∃ a : ℤ, k = 2*a ∧ 15 ≤ a ∧
      (0 < a/3 + a/5 - a/2 ∨ (21 ≤ a ∧ 0 < a/4 + 2*(a/7) - a/2)) := by
    refine ⟨k/2,?_⟩; rcases hk with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      decide
  obtain ⟨a,rfl,ha,h⟩ := key
  rcases h with h|⟨hb,h⟩
  · obtain ⟨C,hP,hC⟩ := five a ha
    exact ⟨C,hP,by omega⟩
  · obtain ⟨C,hP,hC⟩ := seven a hb
    exact ⟨C,hP,by omega⟩

end Diagonal.Universal

#print axioms Diagonal.Universal.five
#print axioms Diagonal.Universal.seven
#print axioms Diagonal.Universal.smaller
#print axioms Diagonal.Universal.all_even
