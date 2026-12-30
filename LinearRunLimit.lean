import Diagonal
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Upper limit on savings from cyclic arrays of runs

C. T. Terrapin

Only the two span inequalities are needed here. The bound holds even
without separate positivity or gap hypotheses on the arrays.
-/

namespace Diagonal.Rank

open Finset

private lemma shifted {n : ℕ} [NeZero n] (f : Fin n → ℤ) :
    ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1:Fin n)) f

/-- The two choices of sign separately bound the absolute parity imbalance. -/
private theorem summed {n : ℕ} [NeZero n] {a M u : ℤ} (b d : Fin n → ℤ)
    (hb : ∑ i, b i = u) (hd : ∑ i, d i = M)
    (h₁ : ∀ i, d i+2*b (i+1) ≤ 2*a+1)
    (h₂ : ∀ i, 2*a+1 ≤ d i+d (i+1)-2*b i) :
    ∃ e P : ℤ, 0 ≤ e ∧ e = n-M+2*P ∧ 2*u ≤ n*(2*a+1)-M-e ∧
       2*u ≤ 2*M-n*(2*a+1)-(2*e-n) ∧ 2*u ≤ 2*M-n*(2*a+1)+(2*e-n) := by
  let c : Fin n → ℤ := fun i => 1-d i%2
  have he : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => by unfold c; omega
  have hp : ∑ i, c i = ∑ i, (1-d i+2*(d i/2)) := by
    apply sum_congr rfl
    intro i _
    unfold c
    omega
  have l : ∑ i, (d i+2*b (i+1)+c i) ≤ ∑ _ : Fin n, (2*a+1) := by
    apply sum_le_sum
    intro i _
    have := h₁ i
    unfold c
    omega
  have r : ∑ i, (2*a+1+(c i+c (i+1)-1)) ≤ ∑ i, (d i+d (i+1)-2*b i) := by
    apply sum_le_sum
    intro i _
    have := h₂ i
    unfold c
    omega
  have s : ∑ i, (2*a+1-(c i+c (i+1)-1)) ≤ ∑ i, (d i+d (i+1)-2*b i) := by
    apply sum_le_sum
    intro i _
    have := h₂ i
    unfold c
    omega
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,shifted b,shifted d,shifted c,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb,hd,mul_one] at hp l r s
  exact ⟨_,_,he,hp,by linarith,by linarith,by linarith⟩
private theorem small {a U t e P : ℤ}
    (h₁ : 2*U ≤ 3*a+1-t-e)
    (h₂ : 2*U ≤ a+2*t-(2*e-3*a-2))
    (h₃ : 2*U ≤ a+2*t+(2*e-3*a-2))
    (h₄ : e = 3*a+1-t+2*P) :
    U-t+t/2-a/2 ≤ a/3-(a+2)/4+(if a%12=11 then 1 else 0) := by
  have hm : 0 ≤ a%12 := by omega
  have hu : a%12 ≤ 11 := by omega
  interval_cases hx : a%12 <;> split <;> omega

private theorem arithmetic {a n M t u e P : ℤ} (ha : 4 ≤ a) (ht : 0 ≤ t)
    (hm : M = (2*a+1)^2+t) (he : 0 ≤ e) (hp : e = n-M+2*P)
    (h₁ : 2*u ≤ n*(2*a+1)-M-e)
    (h₂ : 2*u ≤ 2*M-n*(2*a+1)-(2*e-n))
    (h₃ : 2*u ≤ 2*M-n*(2*a+1)+(2*e-n)) :
    u-a^2-t+t/2-a/2 ≤ a/3-(a+2)/4+(if a%12=11 then 1 else 0) := by
  by_cases h : u-a^2-t+t/2-a/2 ≤ 0
  · have hn : 0 ≤ a/3-(a+2)/4 := by
      by_cases hl : 14 ≤ a
      · omega
      interval_cases a <;> omega
    split <;> omega
  have hu : 4*(u-a^2) ≤ 4*a+1+t := by linarith
  have ht' : t < 2*a+1 := by omega
  have hn : n = 3*a+2 := by
    rcases lt_trichotomy n (3*a+2) with hl|heq|hl
    · have := mul_le_mul_of_nonneg_right (show n ≤ 3*a+1 by omega)
        (show 0 ≤ 2*a+1 by omega)
      have : 2*(u-a^2) ≤ a-t := by linarith
      omega
    · exact heq
    · have := mul_le_mul_of_nonneg_right (show 3*a+3 ≤ n by omega)
        (show 0 ≤ 2*a+1 by omega)
      have : 2*(u-a^2) ≤ -a-1+2*t := by linarith
      omega
  subst n
  exact small (e := e) (P := P-2*a^2-2*a)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- A formula bound for runs of variable lengths. The start-to-start
distances are `d`, and `b` records the number of low positions in each run.
The index `i+1` is cyclic. No attainment claim is needed for this bound. -/
theorem run_limit {n : ℕ} [NeZero n] {a M t u C : ℤ} (b d : Fin n → ℤ)
    (ha : 4 ≤ a) (ht : 0 ≤ t) (hm : M = (2*a+1)^2+t)
    (hb : ∑ i, b i = u) (hd : ∑ i, d i = M)
    (h₁ : ∀ i, d i+2*b (i+1) ≤ 2*a+1)
    (h₂ : ∀ i, 2*a+1 ≤ d i+d (i+1)-2*b i)
    (hc : C = 1+M-u-t/2) :
    conjectured (2*a)-C ≤ a/3-(a+2)/4+(if a%12=11 then 1 else 0) := by
  obtain ⟨e,P,he,hp,hl,hr,hs⟩ := summed b d hb hd h₁ h₂
  have h := arithmetic ha ht hm he hp hl hr hs
  have hF : conjectured (2*a)-C = u-a^2-t+t/2-a/2 := by
    have hc' : C = 1+(4*a^2+4*a+1+t)-u-t/2 := by rw [hc,hm]; ring
    unfold conjectured
    rw [mul_pow]
    omega
  rwa [hF]

end Diagonal.Rank

#print axioms Diagonal.Rank.run_limit
