import Universal

/-!
# Reusing high colors along the ranked integer coordinate

C. T. Terrapin

The low mask is periodic on the integer line. For a high point, count
highs along the integer line before reducing the count modulo the size
of the high palette. The rank is signed for negative coordinates.
-/

namespace Diagonal.Rank

open Finset

structure Mask where
  q : ℤ
  M : ℤ
  lows : Finset ℤ
  hq : 1 < q
  cap : q*q ≤ M
  sep : ∀ {p r : Point}, coord q p % M ∈ lows → coord q r % M ∈ lows →
          p ≠ r → 1 < distance p r

namespace Mask

variable (u : Mask)

def rest := Ico 0 u.M \ u.lows
def H := (u.rest.card : ℤ) - (u.M-u.q^2)/2
def high (z : ℤ) : ℤ := if z%u.M ∈ u.lows then 0 else 1
def rank (z : ℤ) : ℤ :=
  if 0 ≤ z then ∑ x ∈ Ico 0 z, u.high x else -∑ x ∈ Ico z 0, u.high x

lemma square : 4 ≤ u.q*u.q := by
  have h : 2 ≤ u.q := by linarith [u.hq]
  linarith [mul_le_mul h h (by decide) (by omega)]

lemma mpos : 0 < u.M := by linarith [u.square,u.cap]

lemma consecutive (z : ℤ) : 1 ≤ u.high z + u.high (z+1) := by
  have h : z%u.M ∈ u.lows → (z+1)%u.M ∉ u.lows := by
    intro hp hr
    have hp' : coord u.q (z,0) % u.M ∈ u.lows := by simpa [coord] using hp
    have hr' : coord u.q (z+1,0) % u.M ∈ u.lows := by simpa [coord] using hr
    have := u.sep hp' hr' (by simp)
    simp [distance] at this
    rw [abs_of_pos (by decide : (0:ℤ)<1)] at this
    omega
  unfold high
  split <;> split <;> simp_all

lemma step (z : ℤ) : u.rank (z+1) = u.rank z + u.high z := by
  unfold rank
  by_cases h : 0 ≤ z
  · rw [if_pos (by omega),if_pos h]
    have he : Ico 0 (z+1) = insert z (Ico 0 z) := by
      ext x
      simp only [mem_Ico,mem_insert]
      omega
    rw [he,sum_insert (by simp),add_comm]
  rw [if_neg h]
  have he : Ico z 0 = insert z (Ico (z+1) 0) := by
    ext x
    simp only [mem_Ico,mem_insert]
    omega
  rw [he,sum_insert (by simp)]
  split
  · rw [show z+1=0 by omega]
    simp
  · omega

lemma period (z : ℤ) : u.rank (z+u.M) = u.rank z + (u.rest.card : ℤ) := by
  have hp : ∀ i, u.high (i+u.M) = u.high i := by
    intro i
    unfold high
    rw [Int.add_emod_self]
  induction z using Int.induction_on with
  | hz =>
    rw [zero_add,rank,if_pos u.mpos.le,rank,if_pos le_rfl]
    have hh : u.rest = (Ico 0 u.M).filter fun i => i ∉ u.lows := by
      ext
      simp [rest]
    rw [hh]
    simp only [Ico_self,sum_empty,zero_add]
    calc
      _ = ∑ i ∈ Ico 0 u.M, (if i ∉ u.lows then (1:ℤ) else 0) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hl,hu⟩ := mem_Ico.mp hi
        unfold high
        rw [Int.emod_eq_of_lt hl hu]
        split <;> simp_all
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  | hp i ih =>
    rw [add_right_comm, u.step, u.step, hp, ih]
    omega
  | hn i ih =>
    have e := u.step (-(i:ℤ)-1)
    have f := u.step (-(i:ℤ)-1+u.M)
    rw [sub_add_cancel] at e
    rw [hp, show -(i:ℤ)-1+u.M+1 = -(i:ℤ)+u.M by omega] at f
    omega

lemma mono {x y : ℤ} (h : x ≤ y) : u.rank x ≤ u.rank y := by
  refine Int.le_induction (P := fun z => u.rank x ≤ u.rank z) le_rfl ?_ y h
  · intro z _ ih
    rw [u.step]
    have : 0 ≤ u.high z := by unfold high; split <;> omega
    omega

lemma pairs (x k : ℤ) (hk : 0 ≤ k) : u.rank x+k ≤ u.rank (x+2*k) := by
  refine Int.le_induction (P := fun z => u.rank x+z ≤ u.rank (x+2*z)) (by simp) ?_ k hk
  · intro z _ ih
    rw [show x+2*(z+1) = x+2*z+1+1 by ring,u.step,u.step]
    have := u.consecutive (x+2*z)
    omega

lemma window (x : ℤ) : u.rank (x+u.q*u.q) ≤ u.rank x+u.H := by
  have h := u.cap
  have hp := u.pairs (x+u.q*u.q) ((u.M-u.q*u.q)/2) (by omega)
  have hm := u.mono (show x+u.q*u.q+2*((u.M-u.q*u.q)/2) ≤ x+u.M by omega)
  have he := u.period x
  unfold H
  rw [pow_two]
  omega

lemma positive : 0 < u.H := by
  have h := u.window 0
  have e := u.pairs 0 1 (by omega)
  have f := u.mono (show (0:ℤ)+2*1 ≤ 0+u.q*u.q by linarith [u.square])
  omega

lemma injective {x y : ℤ} (hx : x%u.M ∉ u.lows) (hy : y%u.M ∉ u.lows)
    (hl : x ≤ y) (hu : y < x+u.q*u.q)
    (he : u.rank x % u.H = u.rank y % u.H) : x = y := by
  have ha := u.mono hl
  have hb := u.mono (show y+1 ≤ x+u.q*u.q by omega)
  rw [u.step,show u.high y = 1 by unfold high; rw [if_neg hy]] at hb
  have hc := u.window x
  have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hh
  by_contra! hne
  have hf := u.mono (show x+1 ≤ y by omega)
  rw [u.step,show u.high x = 1 by unfold high; rw [if_neg hx]] at hf
  omega

def label (x : ℤ) : Fin u.H.toNat :=
  ⟨(u.rank x % u.H).toNat, by
    have := Int.emod_lt_of_pos (u.rank x) u.positive
    have := u.positive
    omega⟩

def paint (p : Point) : Fin (u.H.toNat+1) :=
  if coord u.q p % u.M ∈ u.lows then 0 else (u.label (coord u.q p)).succ

lemma high_separated {p r : Point} (hp : coord u.q p % u.M ∉ u.lows)
    (hr : coord u.q r % u.M ∉ u.lows)
    (hc : u.label (coord u.q p) = u.label (coord u.q r)) (hd : p ≠ r) :
    u.q-1 < distance p r := by
  by_contra! bad
  obtain ⟨hx,hy⟩ := max_le_iff.mp bad
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  have hq : 0 < u.q := by linarith [u.hq]
  have h₁ := mul_le_mul_of_nonneg_left yl hq.le
  have h₂ := mul_le_mul_of_nonneg_left yu hq.le
  have he : u.rank (coord u.q p) % u.H = u.rank (coord u.q r) % u.H := by
    have := congrArg Fin.val hc
    simp only [label] at this
    have hp' := Int.emod_nonneg (u.rank (coord u.q p)) u.positive.ne'
    have hr' := Int.emod_nonneg (u.rank (coord u.q r)) u.positive.ne'
    omega
  have eq : coord u.q p = coord u.q r := by
    rcases le_total (coord u.q p) (coord u.q r) with h|h
    · exact u.injective hp hr h (by unfold coord; linarith) he
    exact (u.injective hr hp h (by unfold coord; linarith) he.symm).symm
  have hmod : coord u.q p % u.M = coord u.q r % u.M := by rw [eq]
  exact (not_lt.mpr bad) (high_separation hq u.cap hmod hd)

theorem packing : Packs (u.q-1) (u.H.toNat+1) := by
  refine ⟨u.paint,?_⟩
  intro p r hd he
  unfold paint at he ⊢
  by_cases hp : coord u.q p % u.M ∈ u.lows
  · rw [if_pos hp] at he ⊢
    by_cases hr : coord u.q r % u.M ∈ u.lows
    · rw [if_pos (by simp)]
      exact u.sep hp hr hd
    rw [if_neg hr] at he
    exact False.elim (Fin.succ_ne_zero _ he.symm)
  rw [if_neg hp] at he ⊢
  by_cases hr : coord u.q r % u.M ∈ u.lows
  · rw [if_pos hr] at he
    exact False.elim (Fin.succ_ne_zero _ he)
  rw [if_neg hr] at he
  rw [if_neg (by simp)]
  exact u.high_separated hp hr (Fin.succ_injective _ he) hd

end Mask

/-- A general improvement for any periodic choice of low coordinates. -/
theorem rank_bound {q M : ℤ} (lows : Finset ℤ) (hq : 1 < q) (cap : q*q ≤ M)
    (sep : ∀ {p r : Point}, coord q p % M ∈ lows → coord q r % M ∈ lows →
          p ≠ r → 1 < distance p r) :
    ∃ C : ℕ, Packs (q-1) C ∧
      (C : ℤ) = 1 + ((Ico 0 M \ lows).card : ℤ) - (M-q^2)/2 := by
  let v : Mask := ⟨q,M,lows,hq,cap,sep⟩
  refine ⟨_, v.packing, ?_⟩
  rw [Int.natCast_add, Int.toNat_of_nonneg v.positive.le]
  dsimp [v,Mask.H,Mask.rest]
  ring

/-- The rounded interval construction with compressed high colors. -/
theorem packing {a D R B n : ℤ} (ha : 0 < a) (hR : 0 < R) (hB : 0 < B)
    (hD : R ≤ D) (par : R%2 = D%2) (odd : n%2 = 1) (lo : (n-1)*B ≤ a*R)
    (hi : a*R ≤ (n+1)*B) (cap : (2*a+1)*(2*a+1) ≤ D*(2*a+1)+2*B) :
    ∃ C : ℕ, Packs (2*a) C ∧
      4*(C : ℤ) = 4+3*(D*(2*a+1)+2*B)+D+2*|a*R-n*B|
        -4*((D*(2*a+1)+2*B-(2*a+1)^2)/2) := by
  let u : Universal.Plan := ⟨a,D,R,B,ha,hR,hB,hD,par,n,odd,lo,hi⟩
  have hq : 1 < u.q := by dsimp [Universal.Plan.q,u]; omega
  obtain ⟨C,hc,he⟩ := rank_bound u.lows hq (M := u.N) cap u.low_separation
  rw [show u.q-1 = 2*a by dsimp [Universal.Plan.q,u]; omega] at hc
  refine ⟨C,hc,?_⟩
  change (C : ℤ) = 1 + (u.rest.card : ℤ) - (u.N-u.q^2)/2 at he
  change 4*(C:ℤ) = 4+3*u.N+u.D+2*|u.a*u.R-u.n*u.B|-4*((u.N-u.q^2)/2)
  have hp := u.palette
  omega

end Diagonal.Rank

#print axioms Diagonal.Rank.rank_bound
#print axioms Diagonal.Rank.packing
