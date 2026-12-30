import Universal

/-!
# Upper limit on savings within the rank-compressed interval construction

C. T. Terrapin

This bounds what the formula in `Diagonal.Rank.packing` can save.
It does not impose a lower bound on arbitrary packing colorings.
-/

namespace Diagonal.Rank

private theorem bound {k h n t A E : ℤ}
    (hk : 0 < k) (ht : 0 ≤ t) (hn : 0 < n) (hn' : n%2 = 1)
    (ha : A%2 = 1) (hr : A+n*h ≤ k+1-h)
    (he : 0 ≤ E) (hel : k*A-n*(h+t) ≤ E) (heu : n*(h+t)-k*A ≤ E) :
    6*(h-t-E) ≤ k := by
  by_cases hh : h ≤ t+E
  · omega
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
  have hw := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) he
  have hx : n*(h-t-E) ≤ 2*(n*h)-k := by linarith
  have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ n+1 by omega)
  have hu := mul_le_mul_of_nonneg_left (show n*h+h ≤ k by omega) hn.le
  have hv : 0 ≤ (n-2)*(n-3) := by
    by_cases h' : n ≤ 2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have hr' := mul_nonneg hv hk.le
  have hnpos : 0 < (n+1)*n := mul_pos (by omega) hn
  apply le_of_mul_le_mul_left _ hnpos
  linarith

/-- The saving, before taking the ceiling in the conjecture, is at most k/24. -/
theorem formula_limit {a D R B n C : ℤ} (ha : 0 < a) (hR : 0 < R) (hB : 0 < B)
    (hD : R ≤ D) (par : R%2 = D%2) (odd : n%2 = 1)
    (hi : a*R ≤ (n+1)*B) (cap : (2*a+1)*(2*a+1) ≤ D*(2*a+1)+2*B)
    (count : 4*C = 4+3*(D*(2*a+1)+2*B)+D+2*|a*R-n*B|
      -4*((D*(2*a+1)+2*B-(2*a+1)^2)/2)) :
    6*(3*(2*a)^2 + 7*(2*a) + 8 - 4*C) ≤ 2*a := by
  let k := 2*a
  let h := k+1-D
  let t := D*(k+1)+2*B-(k+1)*(k+1)
  let A := R-n*h
  let E := 2*|a*R-n*B|
  have hn : 0 < n := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show n+1 ≤ 0 by omega) hB.le
    linarith [mul_pos ha hR]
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
  have hh := bound (show 0 < k by unfold k; omega) (show 0 ≤ t by unfold t k; omega)
    hn odd hp (by unfold A h; omega) he hl hu
  have hr : 2*((D*(2*a+1)+2*B-(2*a+1)^2)/2) ≤ D*(2*a+1)+2*B-(2*a+1)^2 := by omega
  unfold E t h k at hh
  linarith

end Diagonal.Rank

#print axioms Diagonal.Rank.formula_limit
