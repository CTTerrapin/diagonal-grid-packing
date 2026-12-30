import Universal
import Mathlib.Tactic.IntervalCases

/-!
# Exact upper limit on savings within the rank-compressed interval construction

C. T. Terrapin

This bounds what the formula in `Diagonal.Rank.packing` can save.
It does not impose a lower bound on arbitrary packing colorings.
-/

namespace Diagonal.Rank

private theorem bound3 {a h t E s : ℤ}
    (h₁ : h ≤ a/2) (h₂ : (h+t)%2 = 0)
    (h₃ : 2*a-3*(h+t) ≤ E) (h₄ : 3*(h+t)-2*a ≤ E)
    (he : 4*s = h-t-E-2*(t%2)+2*(a%2)) :
    s ≤ a/3-(a+2)/4 := by
  let b := (h+t)/2
  have hb : h+t = 2*b := by unfold b; omega
  by_cases hle : b ≤ a/3 <;> omega

private theorem bound5 {a s : ℤ} (ha : 4 ≤ a) (h : 15*(4*s-2*(a%2)) ≤ 4*a)
    (hf : a ≠ 11) (hg : a ≠ 23) :
    s ≤ a/3-(a+2)/4 := by
  by_cases hl : 70 ≤ a
  · omega
  have hm : 0 ≤ a%12 := by omega
  have hu : a%12 ≤ 11 := by omega
  interval_cases hres : a%12 <;> omega

private theorem reduction {a k h n t A E s : ℤ}
    (ha₀ : 4 ≤ a) (hk₀ : k = 2*a)
    (ht : 0 ≤ t) (hn : 0 < n) (hn' : n%2 = 1)
    (ha : A%2 = 1) (hr : A+n*h ≤ k+1-h)
    (he : 0 ≤ E) (hel : k*A-n*(h+t) ≤ E) (heu : n*(h+t)-k*A ≤ E)
    (htp : (h+t)%2 = 0)
    (hs : 4*s = h-t-E-2*(t%2)+2*(a%2)) :
    s ≤ a/3-(a+2)/4 := by
  have hk : 0 < k := by omega
  by_cases hh : h ≤ t+E
  · have : 0 ≤ a/3-(a+2)/4 := by
      by_cases h : 14 ≤ a
      · omega
      interval_cases a <;> omega
    omega
  have hp : 0 < h := by omega
  have hm : 0 < n*h := mul_pos hn hp
  have hz : 0 < A := by
    by_contra! hf
    have hl := mul_nonpos_of_nonneg_of_nonpos hk.le hf
    have hu := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) (show 0 ≤ h+t by omega)
    linarith
  have hA : A = 1 := by
    by_contra! hf
    have hl := mul_le_mul_of_nonneg_left (show 3 ≤ A by omega) hk.le
    have hu := mul_le_mul_of_nonneg_left (show t ≤ h by omega) hn.le
    linarith
  subst A
  have hd : 3 ≤ n := by
    by_contra! hf
    have hl := mul_le_mul_of_nonneg_right (show n ≤ 1 by omega) ht
    linarith

  by_cases h3 : n = 3
  · subst n
    exact bound3 (h := h) (E := E) (by omega) htp (by linarith) (by linarith) hs
  have h5 : 5 ≤ n := by omega
  have hw := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) he
  have hx : n*(h-t-E) ≤ 2*(n*h)-k := by linarith
  have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ n+1 by omega)
  have hu := mul_le_mul_of_nonneg_left (show n*h+h ≤ k by omega) hn.le
  have hv : 0 ≤ (2*n-3)*(n-5) := mul_nonneg (by omega) (by omega)
  have hr' := mul_nonneg hv hk.le
  have hnpos : 0 < (n+1)*n := mul_pos (by omega) hn
  have hh' : 15*(h-t-E) ≤ 2*k := by
    apply le_of_mul_le_mul_left _ hnpos
    linarith
  have hh3 : 3*h ≤ a := by linarith [mul_le_mul_of_nonneg_right h5 hp.le]
  have he' : 1 ≤ t+E := by
    by_contra! hzero
    rw [show t = 0 by omega,add_zero] at hel
    linarith
  by_cases h11 : a = 11
  · omega
  by_cases h23 : a = 23
  · omega
  exact bound5 ha₀ (by omega) h11 h23

/-- For every even radius at least eight, the saving attainable by this
formula is bounded above by an explicit integer. -/
theorem exact_limit {a D R B n C : ℤ} (ha : 4 ≤ a) (hR : 0 < R) (hB : 0 < B)
    (hD : R ≤ D) (par : R%2 = D%2) (odd : n%2 = 1)
    (hi : a*R ≤ (n+1)*B) (cap : (2*a+1)*(2*a+1) ≤ D*(2*a+1)+2*B)
    (count : 4*C = 4+3*(D*(2*a+1)+2*B)+D+2*|a*R-n*B|
      -4*((D*(2*a+1)+2*B-(2*a+1)^2)/2)) :
    conjectured (2*a)-C ≤ a/3-(a+2)/4 := by
  let k := 2*a
  let h := k+1-D
  let t := D*(k+1)+2*B-(k+1)*(k+1)
  let A := R-n*h
  let E := 2*|a*R-n*B|
  have hn : 0 < n := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show n+1 ≤ 0 by omega) hB.le
    linarith [mul_pos (show 0 < a by omega) hR]
  have hp : A%2 = 1 := by
    have he : n = 2*(n/2)+1 := by omega
    have hf : n*h = 2*((n/2)*h)+h := by
      calc
        _ = (2*(n/2)+1)*h := congrArg (· *h) he
        _ = _ := by ring
    unfold A
    rw [hf]
    unfold h k
    omega
  have eq : k*A-n*(h+t) = 2*(a*R-n*B) := by unfold A t h k; ring
  have he : 0 ≤ E := mul_nonneg (by decide) (abs_nonneg _)
  have hl : k*A-n*(h+t) ≤ E := by
    rw [eq]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
  have hu : n*(h+t)-k*A ≤ E := by
    rw [← neg_sub,eq]
    unfold E
    linarith [neg_le_abs (a*R-n*B)]

  have htp : (h+t)%2 = 0 := by
    have ht : h+t = 2*(B-a*h) := by unfold t h k; ring
    rw [ht]
    omega
  have hs : 4*(conjectured (2*a)-C) = h-t-E-2*(t%2)+2*(a%2) := by
    have ht : t = D*(2*a+1)+2*B-(2*a+1)^2 := by unfold t k; ring
    have ce : 4*conjectured (2*a) = 3*(2*a)^2+7*(2*a)+8+2*(a%2) := by
      unfold conjectured
      rw [mul_pow]
      omega
    rw [← ht] at count
    have hm : t%2 = t - 2*(t/2) := by omega
    rw [hm]
    unfold h E k
    linarith
  exact reduction ha (show k = 2*a by rfl) (show 0 ≤ t by unfold t k; omega)
    hn odd hp (by unfold A h; omega) he hl hu htp hs

end Diagonal.Rank

#print axioms Diagonal.Rank.exact_limit
