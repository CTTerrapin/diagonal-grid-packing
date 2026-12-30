import Diagonal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq

/-!
# Packing by alternating intervals

The previous construction sits inside a larger family. Long intervals
have length q+2g and short intervals length q. We use odd positions,
alternating by groups of g and by pairs of short intervals.
-/

namespace Diagonal.Alternating

structure Plan where
  g : ℤ
  e : ℤ
  L : ℤ
  s : ℤ
  hg : 0 < g
  he : 0 < e
  hL : 0 < L
  hs : 0 ≤ s

namespace Plan

variable (u : Plan)

def a := u.g * (2*u.e - 1)
def q := 2*u.a+1
def D := u.L+2*u.s
def N := u.D*u.q+2*u.g*u.L
def start (j : ℤ) := j*u.q + 2*u.g*(min j u.L)
def extra (j : ℤ) := if j < u.L then u.g else 0
def pos (j h : ℤ) := u.start j+2*h+1
def Mark (j h : ℤ) := 0 ≤ j ∧ j < u.D ∧ 0 ≤ h ∧ h < u.a + u.extra j
def bit (j h : ℤ) := (h/u.g + max 0 (j-u.L)) % 2

lemma apos : 0 < u.a := mul_pos u.hg (by linarith [u.he])
lemma qpos : 0 < u.q := by unfold q; linarith [u.apos]
lemma L_le : u.L ≤ u.D := by unfold D; linarith [u.hs]
lemma npos : 0 < u.N := by
  have hd := lt_of_lt_of_le u.hL u.L_le
  unfold N
  linarith [mul_pos hd u.qpos, mul_pos u.hg u.hL]

lemma next (j : ℤ) : u.start (j+1) = u.start j + u.q + 2*u.extra j := by
  unfold start extra
  by_cases h : j < u.L
  · rw [min_eq_left (by omega), min_eq_left h.le, if_pos h]
    ring
  · rw [min_eq_right (by omega), min_eq_right (by omega), if_neg h]
    ring

lemma mono {i j : ℤ} (h : i ≤ j) : u.start i ≤ u.start j := by
  have h₁ := mul_le_mul_of_nonneg_right h u.qpos.le
  have h₂ := mul_le_mul_of_nonneg_left (show min i u.L ≤ min j u.L by omega) u.hg.le
  unfold start
  linarith

lemma endpoints : u.start 0 = 0 ∧ u.start u.D = u.N := by
  unfold start
  rw [min_eq_left u.hL.le, min_eq_right u.L_le]
  exact ⟨by ring, rfl⟩

lemma bounds {j h : ℤ} (hj : u.Mark j h) :
    u.start j < u.pos j h ∧ u.pos j h + 1 < u.start (j+1) ∧
    0 < u.pos j h ∧ u.pos j h + 1 < u.N := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  have hl := u.mono h₁
  have hr := u.mono (show j+1 ≤ u.D by omega)
  have hn := u.next j
  obtain ⟨ha,hb⟩ := u.endpoints
  unfold pos
  unfold q at hn
  omega

lemma unique {i j x y : ℤ} (hi : u.Mark i x) (hj : u.Mark j y)
    (hl : -1 ≤ u.pos i x - u.pos j y) (hr : u.pos i x - u.pos j y ≤ 1) :
    i = j ∧ x = y := by
  obtain ⟨ia,ib,_⟩ := u.bounds hi
  obtain ⟨ja,jb,_⟩ := u.bounds hj
  rcases lt_trichotomy i j with hij|hij|hij
  · have := u.mono (show i+1 ≤ j by omega)
    omega
  · subst j
    unfold pos at hl hr
    omega
  · have := u.mono (show j+1 ≤ i by omega)
    omega

/-- The shift by q carries selected marked positions to unselected marks. -/
lemma shift {j h : ℤ} (hj : u.Mark j h) (hc : u.bit j h = 1) :
    ∃ i x, u.Mark i x ∧ u.bit i x = 0 ∧
       u.pos j h + u.q ≡ u.pos i x [ZMOD u.N] := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  have hg := u.hg
  have hL := u.hL
  have hn : 0 ≤ u.extra (if j+1=u.D then 0 else j+1) := by unfold extra; split <;> omega
  have step : 0 ≤ h - u.extra j ∧ h-u.extra j < u.a ∧
      u.bit (j+1) (h - u.extra j) = 0 := by
    unfold bit at *
    by_cases hy : j < u.L
    · unfold extra at h₄ ⊢
      rw [if_pos hy] at h₄ ⊢
      have h5 : u.g ≤ h := by
        by_contra! f
        rw [Int.ediv_eq_zero_of_lt h₃ f] at hc
        omega
      have h6 : (h-u.g)/u.g = h/u.g - 1 := by
        rw [show h-u.g = h + u.g*(-1) by ring, Int.add_mul_ediv_left _ _ hg.ne']
        omega
      omega
    · unfold extra at h₄ ⊢
      rw [if_neg hy] at h₄ ⊢
      rw [sub_zero]
      omega
  have hp : u.pos j h + u.q = u.pos (j+1) (h - u.extra j) := by
    unfold pos
    rw [u.next]
    ring
  by_cases hlast : j+1 = u.D
  · rw [if_pos hlast] at hn
    refine ⟨0,h-u.extra j, ⟨by omega, by linarith [u.L_le], by omega, by omega⟩, ?_, ?_⟩
    · rcases step with ⟨_,_,hh⟩
      unfold bit at hh ⊢
      rw [hlast] at hh
      unfold D at hh
      have := u.hs
      omega
    · rw [hp,hlast]
      unfold pos
      rw [u.endpoints.1,u.endpoints.2]
      exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  · rw [if_neg hlast] at hn
    exact ⟨j+1,h-u.extra j,⟨by omega,by omega,by omega,by omega⟩,
      step.2.2, by rw [hp]⟩

/-! ## Counting selected positions -/

open Finset

def left := Ico 0 u.L ×ˢ Ico 0 (u.g*u.e)
def right := Ico 0 u.s ×ˢ Ico 0 u.a
def loc (x : ℤ) := x + u.g*(x/u.g+1)
def row (s h : ℤ) := u.L+2*s+1-(h/u.g)%2
def leftMap (w : ℤ × ℤ) := u.pos w.1 (u.loc w.2)
def rightMap (w : ℤ × ℤ) := u.pos (u.row w.1 w.2) w.2
def lows := u.left.image u.leftMap ∪ u.right.image u.rightMap

lemma loc_div (x : ℤ) : u.loc x/u.g = 2*(x/u.g)+1 := by
  unfold loc
  rw [Int.add_mul_ediv_left _ _ u.hg.ne']
  omega

lemma left_valid {w : ℤ × ℤ} (hw : w ∈ u.left) :
    u.Mark w.1 (u.loc w.2) ∧ u.bit w.1 (u.loc w.2) = 1 ∧ w.1 < u.L := by
  simp only [left,mem_product,mem_Ico] at hw
  obtain ⟨⟨hj,hj'⟩,⟨hx,hx'⟩⟩ := hw
  have hd : w.2/u.g < u.e := (Int.ediv_lt_iff_lt_mul u.hg).mpr
    (by rw [mul_comm]; exact hx')
  have hz := Int.ediv_nonneg hx u.hg.le
  have hu := mul_le_mul_of_nonneg_left (show w.2/u.g+1 ≤ u.e by omega) u.hg.le
  have hl := mul_nonneg u.hg.le (show 0 ≤ w.2/u.g+1 by omega)
  refine ⟨⟨hj,lt_of_lt_of_le hj' u.L_le,?_,?_⟩,?_,hj'⟩
  · unfold loc; omega
  · unfold extra loc a
    rw [if_pos hj']
    linarith
  · unfold bit
    rw [u.loc_div]
    omega

lemma right_valid {w : ℤ × ℤ} (hw : w ∈ u.right) :
    u.Mark (u.row w.1 w.2) w.2 ∧ u.bit (u.row w.1 w.2) w.2 = 1 ∧
      u.L ≤ u.row w.1 w.2 := by
  simp only [right,mem_product,mem_Ico] at hw
  have h := u.hL
  have hj : u.L ≤ u.row w.1 w.2 := by unfold row; omega
  unfold Mark bit extra
  rw [if_neg (not_lt.mpr hj)]
  unfold row D
  omega

lemma long_inj : Set.InjOn u.leftMap ↑u.left := by
  intro w hw v hv eq
  have ⟨he,hf⟩ := u.unique (u.left_valid hw).1 (u.left_valid hv).1
    (by change u.leftMap w = u.leftMap v at eq; unfold leftMap at eq; omega)
    (by unfold leftMap at eq; omega)
  have hd := u.loc_div w.2
  rw [hf, u.loc_div] at hd
  have hq : w.2 / u.g = v.2 / u.g := by omega
  unfold loc at hf
  rw [hq] at hf
  exact Prod.ext he (by omega)

lemma short_inj : Set.InjOn u.rightMap ↑u.right := by
  intro w hw v hv eq
  unfold rightMap at eq
  have ⟨he,hf⟩ := u.unique (u.right_valid hw).1 (u.right_valid hv).1
    (by omega) (by omega)
  unfold row at he
  rw [hf] at he
  exact Prod.ext (by omega) hf

lemma separate : Disjoint (u.left.image u.leftMap) (u.right.image u.rightMap) := by
  rw [disjoint_left]
  intro z h₁ h₂
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h₁
  obtain ⟨v,hv,eq⟩ := mem_image.mp h₂
  unfold rightMap leftMap at eq
  have ⟨hw',_,lw⟩ := u.left_valid hw
  have ⟨hv',_,lv⟩ := u.right_valid hv
  have := u.unique hw' hv' (by omega) (by omega)
  omega

lemma number : (u.lows.card : ℤ) = u.L*(u.g*u.e) + u.s*u.a := by
  rw [lows,card_union_of_disjoint u.separate,
    card_image_of_injOn u.long_inj,card_image_of_injOn u.short_inj]
  simp only [left,right,card_product,Int.card_Ico,sub_zero,Int.natCast_add,
    Int.natCast_mul,Int.toNat_of_nonneg u.hL.le,
    Int.toNat_of_nonneg (mul_pos u.hg u.he).le,Int.toNat_of_nonneg u.hs,
    Int.toNat_of_nonneg u.apos.le]

lemma selected {z : ℤ} (hz : z ∈ u.lows) :
    ∃ j h, u.Mark j h ∧ u.bit j h = 1 ∧ z = u.pos j h := by
  rcases mem_union.mp hz with ha|ha
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    have hh := u.left_valid hw
    exact ⟨_,_,hh.1,hh.2.1,rfl⟩
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    have hh := u.right_valid hw
    exact ⟨_,_,hh.1,hh.2.1,rfl⟩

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

lemma palette : ((u.rest.card+1 : ℕ) : ℤ) = 1+u.N-(u.L*(u.g*u.e)+u.s*u.a) := by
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

/-- A family of strict counterexamples with known savings. Pick an odd factor
`2*e-1` of `k/2` and an integer `t` with `g/e ≤ t < g/2`. -/
theorem extension {g e t : ℤ} (he : 1 ≤ e) (ht : 1 ≤ t) (hs : g ≤ t*e) (hgt : 2*t < g) :
    let k := 2*g*(2*e-1)
    ∃ C : ℕ, 8 ≤ k ∧ 2 ∣ k ∧ Packs k C ∧
      conjectured k - C = (2*g-4*t+3)/4 ∧ (C : ℤ) < conjectured k := by
  let k := 2*g*(2*e-1)
  let L := (2*g-t)*(2*e-1)+1
  have he' : 3 ≤ e := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show e ≤ 2 by omega) (show 0 ≤ t by omega)
    omega
  have hg : 3 ≤ g := by omega
  have hl : 0 < L := add_pos (mul_pos (by omega) (by omega)) (by omega)
  let u : Plan := ⟨g,e,L,t*e-g,by omega,by omega,hl,by omega⟩
  have hq : u.q-1 = k := by dsimp [u, Plan.q, Plan.a, k]; ring
  have hn : u.N = u.q*u.q+t := by dsimp [u, L, Plan.N, Plan.D, Plan.q, Plan.a]; ring
  have cap := u.packing (by omega)
  rw [hq] at cap
  have eq : 3*k^2+7*k+8+3 = 2*g-4*t+3 +4*((u.rest.card+1 : ℕ) : ℤ) := by
    rw [u.palette]
    dsimp [u,k,L,Plan.N,Plan.D,Plan.q,Plan.a]
    ring
  have hk : 8 ≤ k := by
    have hb := mul_le_mul_of_nonneg_left (show (5:ℤ) ≤ 2*e-1 by omega) (show 0 ≤ 2*g by omega)
    unfold k
    omega
  have save : conjectured k - ((u.rest.card+1 : ℕ) : ℤ) = (2*g-4*t+3)/4 := by
    unfold conjectured
    rw [eq,Int.add_mul_ediv_left _ _ (by decide)]
    omega
  have win : ((u.rest.card+1 : ℕ) : ℤ) < conjectured k := by omega
  exact ⟨_,hk,⟨g*(2*e-1),by ring⟩,cap,save,win⟩

/-- In particular, every odd divisor `d ≥ 7` of `k/2` with cofactor
`g ≥ 3` gives a strict saving. The lower bound on the saving grows
linearly with the cofactor. -/
theorem odd_factor {g d : ℤ} (hg : 3 ≤ g) (hd : 7 ≤ d) (ho : Odd d) :
    let k := 2*g*d
    ∃ C : ℕ, 8 ≤ k ∧ 2 ∣ k ∧ Packs k C ∧ (C : ℤ) < conjectured k ∧
      g-4 ≤ 4*(conjectured k-C) := by
  obtain ⟨x,hx⟩ := ho
  let e := x+1
  have e4 : 4 ≤ e := by unfold e; omega
  have ep : 0 < e := by omega
  let t := (g-1)/e+1
  have hp : 1 ≤ t := by
    have := Int.ediv_nonneg (show 0 ≤ g-1 by omega) ep.le
    unfold t
    omega
  have hs : g ≤ t*e := by
    have := (Int.ediv_lt_iff_lt_mul ep).mp (show (g-1)/e < t by unfold t; omega)
    omega
  have hu : 4*(t-1) ≤ g-1 := by
    have h₁ : (t-1)*e ≤ g-1 := by
      by_contra! h
      have := (Int.ediv_lt_iff_lt_mul ep).mpr h
      unfold t at this
      omega
    have := mul_le_mul_of_nonneg_left e4 (show 0 ≤ t-1 by omega)
    omega
  have hh := extension (show 1 ≤ e by omega) hp hs (by omega)
  have he : 2*e-1 = d := by unfold e; omega
  rw [he] at hh
  obtain ⟨C,hk,hk',hf,hc,hh'⟩ := hh
  exact ⟨C,hk,hk',hf,hh',by omega⟩

theorem case72 : Packs 72 4015 ∧ conjectured 72 = 4016 := by
  have hm := extension (g := 4) (e := 5) (t := 1) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C,_,_,hc,hs,_⟩ := hm
  have he : conjectured 72 = 4016 := by decide
  change conjectured 72 - C = 1 at hs
  have hC : C = 4015 := by omega
  subst C
  exact ⟨hc,he⟩

end Diagonal.Alternating

#print axioms Diagonal.Alternating.extension
#print axioms Diagonal.Alternating.odd_factor
#print axioms Diagonal.Alternating.case72
