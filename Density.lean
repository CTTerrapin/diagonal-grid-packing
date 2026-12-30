import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of integers with a sufficiently large odd factor

A finite sieve suffices. Choose a set of primes at least seven with
large reciprocal sum. The product of these primes has small totient
ratio. All sufficiently large exceptions must be coprime to the product.
-/

open Finset Filter Topology

namespace OddFactorSieve

/-- Concatenating disjoint prime blocks makes the reciprocal sum as large
as desired, even when the first primes are excluded. -/
private lemma blocks (r k : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ k ≤ p) ∧
      (r : ℝ) / 2 ≤ ∑ p ∈ s, (1 : ℝ) / p := by
  induction r generalizing k with
  | zero => exact ⟨∅, by simp⟩
  | succ r ih =>
    let m := (4 ^ (k.primesBelow.card + 1)).succ
    let b := m.primesBelow \ k.primesBelow
    obtain ⟨s, hs, hsum⟩ := ih (m + k)
    have hb : ∀ p ∈ b, p.Prime ∧ k ≤ p := by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
      have hprime := Nat.prime_of_mem_primesBelow hp₁
      exact ⟨hprime, le_of_not_gt fun h => hp₂ (Nat.mem_primesBelow.mpr ⟨h, hprime⟩)⟩
    have hdis : Disjoint b s := by
      refine disjoint_left.mpr ?_
      intro p hpb hps
      have hlt : p < m := (Nat.mem_primesBelow.mp (mem_sdiff.mp hpb).1).1
      have hge := (hs p hps).2
      omega
    refine ⟨b ∪ s, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact hb p h
      · exact ⟨(hs p h).1, le_trans (Nat.le_add_left k m) (hs p h).2⟩
    · rw [sum_union hdis, Nat.cast_succ]
      have hhalf : 1 / 2 ≤ ∑ p ∈ b, (1 : ℝ) / p := one_half_le_sum_primes_ge_one_div k
      linarith

/-- A convenient upper bound for a finite product of sieve factors. -/
private lemma product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) * (1 + ∑ p ∈ s, (1 : ℝ) / p) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hprod : 0 ≤ ∏ q ∈ s, (1 - (q : ℝ)⁻¹) := by
      refine prod_nonneg fun q hq => sub_nonneg.mpr ?_
      apply inv_le_one_of_one_le₀
      exact_mod_cast (hs' q hq).one_lt.le
    have hsum : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := sum_nonneg fun _ _ => by positivity
    rw [prod_insert hp, sum_insert hp, one_div, mul_comm (1 - (p : ℝ)⁻¹), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hprod) (ih hs')
    nlinarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)) hsum,
      sq_nonneg (p : ℝ)⁻¹]

/-- Build a positive modulus whose prime factors are large and whose
totient is at most a specified positive fraction of the modulus. -/
private lemma sieve_modulus (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ (∀ p ∈ m.primeFactors, 7 ≤ p) ∧
      (m.totient : ℝ) ≤ ε * m := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  obtain ⟨s, hs, hsum⟩ := blocks r 7
  let m := ∏ p ∈ s, p
  have hp : ∀ p ∈ s, p.Prime := fun p h => (hs p h).1
  have hm : 0 < m := Finset.prod_pos (fun p h => (hp p h).pos)
  have hf : m.primeFactors = s := Nat.primeFactors_prod hp
  refine ⟨m, hm, by rw [hf]; exact fun p h => (hs p h).2, ?_⟩
  have heq : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    simpa only [hf, Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using h
  have hlarge : 1 < ε * (1 + ∑ p ∈ s, (1 : ℝ) / p) := by
    have h := (div_lt_iff₀ hε).mp hr
    nlinarith [mul_le_mul_of_nonneg_left hsum hε.le]
  have hpos : 0 < (1 + ∑ p ∈ s, (1 : ℝ) / p) := by positivity
  rw [heq, mul_comm ε]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul_right hpos).mp ((product_bound s hp).trans hlarge.le)

private lemma count_exceptions (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ g d : ℕ, 3 ≤ g → 7 ≤ d → Odd d → P (g * d))
    {m : ℕ} (hm : 0 < m) (hf : ∀ p ∈ m.primeFactors, 7 ≤ p) (n : ℕ) :
    ((range n).filter (fun h => ¬ P h)).card ≤ 3 * m + m.totient * (n / m + 1) := by
  have hsub : (range n).filter (fun h => ¬ P h) ⊆
      range (3 * m) ∪ (Ico 0 (0 + n)).filter (fun h => m.Coprime h) := by
    intro h hh
    obtain ⟨hr, hnot⟩ := mem_filter.mp hh
    apply mem_union.mpr
    by_cases hsmall : h < 3 * m
    · exact Or.inl (mem_range.mpr hsmall)
    right
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, by simpa using mem_range.mp hr⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
    have hpm := hd.trans (Nat.gcd_dvd_left m h)
    have hph := hd.trans (Nat.gcd_dvd_right m h)
    have h7 := hf p ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, hpm⟩)
    obtain ⟨g, rfl⟩ := hph
    have h3 : 3 ≤ g :=
      (Nat.mul_le_mul_left_iff hp.pos).mp <| calc
        p * 3 = 3 * p := Nat.mul_comm _ _
        _ ≤ 3 * m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hpm)
        _ ≤ p * g := le_of_not_gt hsmall
    exact hnot (by rw [Nat.mul_comm]; exact hP g p h3 h7 (hp.odd_of_ne_two (by omega)))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  exact Nat.add_le_add_left (Nat.Ico_filter_coprime_le 0 n hm) _

end OddFactorSieve

/-- If the predicate holds at every multiple of an odd number at least
seven with multiplier at least three, its exceptions have density zero. -/
theorem density_zero_exceptions (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ g d : ℕ, 3 ≤ g → 7 ≤ d → Odd d → P (g * d)) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter (fun h => ¬ P h)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨m, hm, hf, hφ⟩ := OddFactorSieve.sieve_modulus (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * (m : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : 8 * (m : ℝ) / ε < n := hN.trans_le (by exact_mod_cast hn)
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnpos]
  have hc := Nat.cast_le (α := ℝ) |>.mpr (OddFactorSieve.count_exceptions P hP hm hf n)
  push_cast at hc
  have hmain : (m.totient : ℝ) * ↑(n / m : ℕ) ≤ ε / 2 * n := by
    calc
      _ ≤ (ε / 2 * (m : ℝ)) * ((n : ℝ) / m) :=
        mul_le_mul hφ Nat.cast_div_le (by positivity) (by positivity)
      _ = ε / 2 * n := by rw [mul_assoc, mul_div_cancel₀ _ hm'.ne']
  have hsmall : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hbig := (div_lt_iff₀ hε).mp hn'
  linarith
