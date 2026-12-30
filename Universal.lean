import Diagonal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A uniform improvement for all sufficiently large even radii

C. T. Terrapin

The sloping boundaries S are rounded up. The row coordinate is y,
so the offset of a mark within its row is 2*(y-S j)+1.
-/

namespace Diagonal.Universal

open Finset

structure Plan where
  a : ℤ
  D : ℤ
  R : ℤ
  B : ℤ
  ha : 0 < a
  hR : 0 < R
  hB : 0 < B
  hD : R ≤ D
  par : R%2 = D%2
  n : ℤ
  odd : n%2 = 1
  lo : (n-1)*B ≤ a*R
  hi : a*R ≤ (n+1)*B

namespace Plan

variable (u : Plan)

def q := 2*u.a+1
def N := u.D*u.q+2*u.B
def S (j : ℤ) := - ((-(min j u.R * u.B)) / u.R)
def f (y : ℤ) := (y*u.R)/u.B
def start (j : ℤ) := j*u.q + 2*u.S j
def pos (j y : ℤ) := j*u.q + 2*y+1
def Mark (j y : ℤ) := 0 ≤ j ∧ j < u.D ∧ u.S j ≤ y ∧ y < u.S (j+1)+u.a
def bit (j y : ℤ) := (u.f y+j)%2

lemma qpos : 0 < u.q := by unfold q; linarith [u.ha]
lemma dpos : 0 < u.D := lt_of_lt_of_le u.hR u.hD
lemma npos : 0 < u.N := by unfold N; linarith [mul_pos u.dpos u.qpos,u.hB]

lemma mono {i j : ℤ} (h : i ≤ j) : u.S i ≤ u.S j := by
  unfold S
  exact neg_le_neg (Int.ediv_le_ediv u.hR (neg_le_neg
    (mul_le_mul_of_nonneg_right (by omega) u.hB.le)))

lemma s0 : u.S 0 = 0 := by simp [S,min_eq_left u.hR.le]
lemma sD : u.S u.D = u.B := by
  unfold S
  rw [min_eq_right u.hD,← mul_neg,Int.mul_ediv_cancel_left _ u.hR.ne',neg_neg]

lemma wraps (y : ℤ) : u.f (y+u.B) = u.f y+u.R := by
  unfold f
  rw [add_mul,Int.add_mul_ediv_left _ _ u.hB.ne']

lemma level {j y : ℤ} (hl : u.S j ≤ y) (hu : y < u.S (j+1)) : u.f y = j := by
  have jr : j < u.R := by
    by_contra! h
    unfold S at hl hu
    rw [min_eq_right h] at hl
    rw [min_eq_right (by omega)] at hu
    omega
  unfold S at hl hu
  rw [min_eq_left jr.le] at hl
  rw [min_eq_left (by omega)] at hu
  have h₁ := (Int.le_ediv_iff_mul_le u.hR).mp
    (show -y ≤ -(j*u.B)/u.R by omega)
  have h₂ := (Int.ediv_lt_iff_lt_mul u.hR).mp
    (show -((j+1)*u.B)/u.R < -y by omega)
  exact le_antisymm (Int.lt_add_one_iff.mp
      ((Int.ediv_lt_iff_lt_mul u.hB).mpr (by linarith)))
    ((Int.le_ediv_iff_mul_le u.hB).mpr (by linarith))

lemma bounds {j y : ℤ} (hj : u.Mark j y) :
    u.start j < u.pos j y ∧ u.pos j y + 1 < u.start (j+1) ∧
    0 < u.pos j y ∧ u.pos j y + 1 < u.N := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  have hl := u.mono h₁
  have hr := u.mono (show j+1 ≤ u.D by omega)
  rw [u.s0] at hl
  rw [u.sD] at hr
  have hq := mul_nonneg h₁ u.qpos.le
  have he := mul_le_mul_of_nonneg_right (show j+1 ≤ u.D by omega) u.qpos.le
  unfold pos start N
  rw [add_mul,one_mul] at he ⊢
  unfold q at *
  omega

lemma ordered {i j : ℤ} (h : i ≤ j) : u.start i ≤ u.start j := by
  unfold start
  linarith [mul_le_mul_of_nonneg_right h u.qpos.le,u.mono h]
lemma unique {i j x y : ℤ} (hi : u.Mark i x) (hj : u.Mark j y)
    (hl : -1 ≤ u.pos i x - u.pos j y) (hr : u.pos i x - u.pos j y ≤ 1) :
    i = j ∧ x = y := by
  obtain ⟨ia,ib,_⟩ := u.bounds hi
  obtain ⟨ja,jb,_⟩ := u.bounds hj
  rcases lt_trichotomy i j with hij|hij|hij
  · have := u.ordered (show i+1 ≤ j by omega)
    omega
  · subst j
    unfold pos at hl hr
    omega
  · have := u.ordered (show j+1 ≤ i by omega)
    omega

lemma first_zero {j y : ℤ} (hl : u.S j ≤ y) (hu : y < u.S (j+1)) :
    u.bit j y = 0 := by unfold bit; rw [u.level hl hu]; omega

lemma bit_wrap (x : ℤ) : u.bit u.D (x+u.B) = u.bit 0 x := by
  unfold bit
  rw [u.wraps]
  have := u.par
  omega

lemma shift {j y : ℤ} (hj : u.Mark j y) (hc : u.bit j y = 1) :
    ∃ i x, u.Mark i x ∧ u.bit i x = 0 ∧
       u.pos j y + u.q ≡ u.pos i x [ZMOD u.N] := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  have hy : u.S (j+1) ≤ y := by
    by_contra! h
    have := u.first_zero h₃ h
    omega
  have hb : u.bit (j+1) y = 0 := by unfold bit at *; omega
  by_cases hlast : j+1 = u.D
  · rw [hlast,u.sD] at hy h₄
    have := u.mono (show (0 : ℤ) ≤ 0+1 by omega)
    have := u.s0
    have := u.dpos
    refine ⟨0,y-u.B,⟨by omega,by omega,by omega,by omega⟩,?_,?_⟩
    · rw [← u.bit_wrap,sub_add_cancel,← hlast]
      exact hb
    · exact Int.modEq_iff_dvd.mpr ⟨-1,by unfold pos N; rw [← hlast]; ring⟩
  · have := u.mono (show j+1 ≤ j+1+1 by omega)
    exact ⟨j+1,y,⟨by omega,by omega,hy,by omega⟩,hb,by unfold pos; rw [add_mul,one_mul]; ring_nf; rfl⟩

/-! ## Counting by contiguous sums -/

def partialSum (f : ℤ → ℤ) (z : ℤ) := ∑ x ∈ Ico 0 z, f x

lemma interval (f : ℤ → ℤ) {l r : ℤ} (hl : 0 ≤ l) (hr : l ≤ r) :
    ∑ y ∈ Ico l r, f y = partialSum f r - partialSum f l := by
  have hd : Disjoint (Ico 0 l) (Ico l r) := by
    rw [disjoint_left]
    simp only [mem_Ico]
    omega
  have he : Ico 0 l ∪ Ico l r = Ico 0 r := by
    ext
    simp only [mem_union,mem_Ico]
    omega
  unfold partialSum
  rw [← he,sum_union hd]
  omega

lemma telescoping (f : ℤ → ℤ) {m : ℤ} (hm : 0 < m) :
    ∑ i ∈ Ico 0 m, (f (i+1)-f i) = f m-f 0 := by
  rw [sum_sub_distrib, sum_Ico_add' f,zero_add,interval f (by omega) (by omega)]
  have h : ∀ z : ℤ, 0 ≤ z → partialSum f (z+1) - partialSum f z = f z := by
    intro z hz
    rw [← interval f hz (by omega)]
    have eq : Ico z (z+1) = {z} := by ext x; simp only [mem_Ico,mem_singleton]; omega
    rw [eq,sum_singleton]
  have hf : partialSum f 0 = 0 := by simp [partialSum]
  change partialSum f (m+1)-partialSum f 1-partialSum f m = _
  have h₁ := h m hm.le
  have h₂ := h 0 le_rfl
  rw [zero_add] at h₂
  omega

lemma sumconst (c : ℤ) {x y : ℤ} (h : x ≤ y) :
    ∑ _ ∈ Ico x y, c = (y-x)*c := by
  rw [sum_const,Int.card_Ico,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)]

lemma mass :
    ∑ y ∈ Ico 0 u.B, (u.f (y+u.a)-u.f y) = u.a*u.R := by
  have ht : ∑ y ∈ Ico 0 u.a, (u.f (y+u.B)-u.f y) = u.a*u.R := by
    simp only [u.wraps,add_sub_cancel_left]
    rw [sumconst _ u.ha.le,sub_zero]
  have ha := u.ha
  have hb := u.hB
  rw [sum_sub_distrib,sum_Ico_add' u.f,zero_add,interval u.f ha.le (by omega)] 
  rw [sum_sub_distrib,sum_Ico_add' u.f,zero_add,interval u.f hb.le (by omega),add_comm u.a u.B] at ht
  change partialSum u.f (u.B+u.a)-partialSum u.f u.a-partialSum u.f u.B = _
  change partialSum u.f (u.B+u.a)-partialSum u.f u.B-partialSum u.f u.a = _ at ht
  omega

def tailBit (y : ℤ) := (u.f (y+u.a)-u.f y)%2

lemma diff {c : ℤ} (lo : c*u.B ≤ u.a*u.R) (hi : u.a*u.R ≤ (c+1)*u.B)
    (y : ℤ) : c ≤ u.f (y+u.a)-u.f y ∧ u.f (y+u.a)-u.f y ≤ c+1 := by
  have h₁ := Int.ediv_mul_le (y*u.R) u.hB.ne'
  have h₂ := (Int.ediv_lt_iff_lt_mul u.hB).mp
    (show (y*u.R)/u.B < (y*u.R)/u.B+1 by omega)
  unfold f
  have h₃ : c + (y*u.R)/u.B ≤ ((y+u.a)*u.R)/u.B :=
    (Int.le_ediv_iff_mul_le u.hB).mpr (by linarith)
  have h₄ : ((y+u.a)*u.R)/u.B < (y*u.R)/u.B+c+2 :=
    (Int.ediv_lt_iff_lt_mul u.hB).mpr (by linarith)
  omega

lemma tail_sum :
    partialSum u.tailBit u.B = u.B - |u.a*u.R-u.n*u.B| := by
  have ho := u.odd
  unfold partialSum
  rcases le_total (u.n*u.B) (u.a*u.R) with h|h
  · have he : ∀ y, u.tailBit y = u.n+1-(u.f (y+u.a)-u.f y) := by
      intro y
      have := u.diff h u.hi y
      unfold tailBit
      omega
    simp only [he]
    rw [sum_sub_distrib]
    have hh := u.mass

    rw [sumconst _ u.hB.le,sub_zero,hh,abs_of_nonneg (by omega)]
    ring
  · have he : ∀ y, u.tailBit y = (u.f (y+u.a)-u.f y)-(u.n-1) := by
      intro y
      have := u.diff u.lo (by rw [sub_add_cancel]; exact h) y
      unfold tailBit
      omega
    simp only [he]
    rw [sum_sub_distrib]
    have hh := u.mass

    rw [sumconst _ u.hB.le,sub_zero,hh,abs_of_nonpos (by omega)]
    ring

def count (j : ℤ) := ∑ y ∈ Ico (u.S j) (u.S (j+1)+u.a), u.bit j y
def initial (j : ℤ) := ∑ y ∈ Ico (u.S j) (u.S j+u.a), u.bit j y
def tailCount (j : ℤ) := partialSum u.tailBit (u.S j)

lemma nonneg {j : ℤ} (hj : 0 ≤ j) : 0 ≤ u.S j := by
  have := u.mono hj
  rw [u.s0] at this
  exact this

lemma row_count {j : ℤ} (hj : 0 ≤ j) :
    u.count j = u.initial j+(u.tailCount (j+1)-u.tailCount j) := by
  have hm := u.mono (show j ≤ j+1 by omega)
  have ha := u.ha
  have hs := u.nonneg hj
  have he : ∑ y ∈ Ico (u.S j) (u.S (j+1)), u.bit j (y+u.a) =
      ∑ y ∈ Ico (u.S j) (u.S (j+1)), u.tailBit y := by
    apply sum_congr rfl
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ico.mp hy
    unfold bit tailBit
    rw [u.level hl hu]
    omega
  rw [sum_Ico_add',interval _ (by omega) (by omega),interval _ hs hm] at he
  unfold count initial tailCount
  rw [interval _ hs (by omega),interval _ hs (by omega)]
  omega

lemma row_shift {j : ℤ} (hj : 0 ≤ j) : u.count j + u.initial (j+1) = u.a := by
  have hm := u.mono (show j ≤ j+1 by omega)
  have ha := u.ha
  have hs := u.nonneg hj
  have he : ∑ y ∈ Ico (u.S j) (u.S (j+1)), u.bit j y = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ico.mp hy
    exact u.first_zero hl hu
  have hc : ∑ y ∈ Ico (u.S (j+1)) (u.S (j+1)+u.a), (u.bit j y + u.bit (j+1) y) = u.a := by
    have ht : ∀ y, u.bit j y + u.bit (j+1) y = 1 := by intro y; unfold bit; omega
    simp only [ht]
    rw [sumconst _ (by omega)]
    ring
  rw [interval _ hs hm] at he
  rw [sum_add_distrib,interval _ (by omega) (by omega)] at hc
  unfold count initial
  rw [interval _ hs (by omega)]
  omega

lemma initial_wrap : u.initial u.D = u.initial 0 := by
  unfold initial
  rw [u.sD,u.s0,zero_add]
  have h := sum_Ico_add' (u.bit u.D) 0 u.a u.B
  simp only [u.bit_wrap,zero_add] at h
  rw [add_comm u.B u.a]
  exact h.symm

lemma total :
    2*(∑ j ∈ Ico 0 u.D, u.count j) = u.D*u.a+u.B-|u.a*u.R-u.n*u.B| := by
  have ht : ∑ j ∈ Ico 0 u.D, (2*u.count j) =
      ∑ j ∈ Ico 0 u.D, (u.a+(u.tailCount (j+1)-u.tailCount j)-
        (u.initial (j+1)-u.initial j)) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hl,_⟩ := mem_Ico.mp hj
    have := u.row_count hl
    have := u.row_shift hl
    omega
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,telescoping _ u.dpos,telescoping _ u.dpos,
    u.initial_wrap,sumconst _ u.dpos.le,sub_zero] at ht
  unfold tailCount at ht
  rw [u.sD,u.s0,u.tail_sum] at ht
  have he : partialSum u.tailBit 0 = 0 := by simp [partialSum]
  omega

/-! ## Counting distinct residues -/

def selectedRow (j : ℤ) :=
  ((Ico (u.S j) (u.S (j+1)+u.a)).filter fun y => u.bit j y = 1).image (u.pos j)

def lows := (Ico 0 u.D).biUnion u.selectedRow

lemma row_card (j : ℤ) : ((u.selectedRow j).card : ℤ) = u.count j := by
  have hinj : Function.Injective (u.pos j) := by
    intro x y he
    unfold pos at he
    omega
  unfold selectedRow count
  rw [card_image_of_injective _ hinj]
  have he : ∀ y, u.bit j y = if u.bit j y = 1 then 1 else 0 := by
    intro y
    unfold bit
    split <;> omega
  symm
  calc
    _ = ∑ y ∈ Ico (u.S j) (u.S (j+1)+u.a), (if u.bit j y = 1 then (1:ℤ) else 0) :=
      sum_congr rfl (fun y _ => he y)
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma from_row {j z : ℤ} (hj : j ∈ Ico 0 u.D) (hz : z ∈ u.selectedRow j) :
    ∃ y, u.Mark j y ∧ u.bit j y = 1 ∧ z = u.pos j y := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨h,he⟩ := mem_filter.mp hy
  exact ⟨y,⟨h₁,h₂,mem_Ico.mp h⟩,he,rfl⟩

lemma selected {z : ℤ} (hz : z ∈ u.lows) :
    ∃ j h, u.Mark j h ∧ u.bit j h = 1 ∧ z = u.pos j h := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
  exact ⟨j,u.from_row hj h⟩

lemma number : 4*(u.lows.card : ℤ) = u.N-u.D-2*|u.a*u.R-u.n*u.B| := by
  have hd : (↑(Ico 0 u.D) : Set ℤ).PairwiseDisjoint u.selectedRow := by
    intro i hi j hj hne
    change Disjoint (u.selectedRow i) (u.selectedRow j)
    rw [disjoint_left]
    intro z h₁ h₂
    obtain ⟨x,hx,_,rfl⟩ := u.from_row hi h₁
    obtain ⟨y,hy,_,he⟩ := u.from_row hj h₂
    exact hne (u.unique hx hy (by omega) (by omega)).1
  unfold lows N q
  rw [card_biUnion hd, Nat.cast_sum]
  simp only [u.row_card]
  linarith [u.total]
/-! ## Separation of the low color on the grid -/

lemma close {x y i j h k : ℤ} (hi : u.Mark i h) (hj : u.Mark j k)
    (hx : x ≡ u.pos i h [ZMOD u.N]) (hy : y ≡ u.pos j k [ZMOD u.N])
    (h₁ : -1 ≤ x-y) (h₂ : x-y ≤ 1) : x = y ∧ u.bit i h = u.bit j k := by
  have hp := (u.bounds hi).2.2
  have hr := (u.bounds hj).2.2
  have hs : u.pos i h ≡ u.pos j k + (x-y) [ZMOD u.N] := by
    calc
      u.pos i h ≡ x [ZMOD u.N] := hx.symm
      _ = y+(x-y) := by ring
      _ ≡ _ [ZMOD u.N] := hy.add (Int.ModEq.refl _)
  change u.pos i h % u.N = (u.pos j k + (x-y)) % u.N at hs
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hs
  obtain ⟨rfl,rfl⟩ := u.unique hi hj (by omega) (by omega)
  exact ⟨by omega,rfl⟩

lemma present {x : ℤ} (hx : x % u.N ∈ u.lows) :
    ∃ i h, u.Mark i h ∧ u.bit i h = 1 ∧ x ≡ u.pos i h [ZMOD u.N] := by
  obtain ⟨i,h,hi,hb,he⟩ := u.selected hx
  refine ⟨i,h,hi,hb,?_⟩
  rw [← he]
  exact (Int.mod_modEq _ _).symm

lemma up {p r : Point} (hp : coord u.q p % u.N ∈ u.lows) (hr : coord u.q r % u.N ∈ u.lows)
    (h₁ : -1 ≤ p.1-r.1) (h₂ : p.1-r.1 ≤ 1) (hy : p.2 = r.2+1) : False := by
  obtain ⟨i,h,hi,bi,hx⟩ := u.present hp
  obtain ⟨j,k,hj,bj,hz⟩ := u.present hr
  obtain ⟨v,w,hv,bv,hshift⟩ := u.shift hi bi
  have hx' := (hx.add (Int.ModEq.refl u.q)).trans hshift
  have e : coord u.q p+u.q-coord u.q r = p.1-r.1 := by unfold coord; rw [hy]; ring
  have := u.close hv hj hx' hz (by omega) (by omega)
  omega

lemma low_separation {p r : Point} (hp : coord u.q p % u.N ∈ u.lows)
    (hr : coord u.q r % u.N ∈ u.lows) (hd : p ≠ r) : 1 < distance p r := by
  by_contra! bad
  obtain ⟨hx,hy⟩ := max_le_iff.mp bad
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  by_cases hh : p.2 = r.2+1
  · exact u.up hp hr xl xu hh
  by_cases hk : r.2 = p.2+1
  · exact u.up hr hp (by omega) (by omega) hk
  have he : p.2 = r.2 := by omega
  obtain ⟨i,h,hi,_,hx⟩ := u.present hp
  obtain ⟨j,k,hj,_,hz⟩ := u.present hr
  have e : coord u.q p-coord u.q r = p.1-r.1 := by unfold coord; rw [he]; ring
  have := u.close hi hj hx hz (by omega) (by omega)
  exact hd (Prod.ext (by omega) he)

/-! ## Relabeling into a finite palette -/

def rest := Ico 0 u.N \ u.lows

lemma sub : u.lows ⊆ Ico 0 u.N := by
  intro z hz
  obtain ⟨_,_,hi,_,rfl⟩ := u.selected hz
  have := (u.bounds hi).2.2
  exact mem_Ico.mpr ⟨by omega,by omega⟩

lemma palette : 4*((u.rest.card+1 : ℕ) : ℤ) = 4+3*u.N+u.D+2*|u.a*u.R-u.n*u.B| := by
  have hc := card_sdiff_add_card_eq_card u.sub
  rw [Int.card_Ico,sub_zero] at hc
  unfold rest
  have := u.number
  have := u.npos
  omega

noncomputable def paint (p : Point) : Fin (u.rest.card+1) :=
  if h : coord u.q p % u.N ∈ u.lows then 0 else
    (u.rest.equivFin ⟨coord u.q p % u.N,mem_sdiff.mpr ⟨mem_Ico.mpr
      ⟨Int.emod_nonneg _ u.npos.ne', Int.emod_lt_of_pos _ u.npos⟩, h⟩⟩).succ

theorem packing (hM : u.q*u.q ≤ u.N) : Packs (u.q-1) (u.rest.card+1) := by
  refine ⟨u.paint,?_⟩
  intro p r hd he
  unfold paint at he ⊢
  by_cases hp : coord u.q p % u.N ∈ u.lows
  · rw [dif_pos hp] at he ⊢
    by_cases hr : coord u.q r % u.N ∈ u.lows
    · rw [if_pos (by simp)]
      exact u.low_separation hp hr hd
    rw [dif_neg hr] at he
    exact False.elim (Fin.succ_ne_zero _ he.symm)
  rw [dif_neg hp] at he ⊢
  by_cases hr : coord u.q r % u.N ∈ u.lows
  · rw [dif_pos hr] at he
    exact False.elim (Fin.succ_ne_zero _ he)
  rw [dif_neg hr] at he
  rw [if_neg (by simp)]
  have eq := u.rest.equivFin.injective (Fin.succ_injective _ he)
  exact high_separation u.qpos hM (congrArg Subtype.val eq) hd

end Plan

theorem packing {a D R B n : ℤ} (ha : 0 < a) (hR : 0 < R) (hB : 0 < B)
    (hD : R ≤ D) (par : R%2 = D%2) (odd : n%2 = 1) (lo : (n-1)*B ≤ a*R)
    (hi : a*R ≤ (n+1)*B) (cap : (2*a+1)*(2*a+1) ≤ D*(2*a+1)+2*B) :
    ∃ C : ℕ, Packs (2*a) C ∧ 4*(C:ℤ) = 4+3*(D*(2*a+1)+2*B)+D+2*|a*R-n*B| := by
  let u : Plan := ⟨a,D,R,B,ha,hR,hB,hD,par,n,odd,lo,hi⟩
  have hp := u.packing cap
  have he : u.q-1 = 2*a := by dsimp [Plan.q,u]; omega
  rw [he] at hp
  exact ⟨_,hp,u.palette⟩

end Diagonal.Universal

#print axioms Diagonal.Universal.packing
