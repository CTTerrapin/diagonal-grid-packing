import Rank
import Mathlib.Data.Finset.Prod

/-!
# A six-run construction for k = 24g - 2

C. T. Terrapin

Each full word has 24g - 2 low positions. A final partial copy
omits the last run. The seam back to the first copy is checked
separately. The high colors use the signed rank from Rank.lean.
-/

namespace Diagonal.Rank

namespace Six

open Finset

def L (g : ℤ) := 96*g-5
def M (g : ℤ) := (6*g-1)*L g + 80*g-4

def loc (g w : ℤ) := 2*w +
  if w < 4*g then 8*g else
  if w < 8*g-1 then 16*g else
  if w < 12*g-1 then 24*g+1 else
  if w < 16*g-1 then 32*g-1 else
  if w < 20*g-2 then 40*g else 48*g

def Run (x l r : ℤ) := l ≤ x ∧ x ≤ r ∧ (x-l)%2 = 0

def Mark (g x : ℤ) := Run x (8*g) (16*g-2) ∨ Run x (24*g) (32*g-4) ∨
    Run x (40*g-1) (48*g-3) ∨ Run x (56*g-3) (64*g-5) ∨
    Run x (72*g-2) (80*g-6) ∨ Run x (88*g-4) (96*g-6)

def Bad (g d : ℤ) := d = 1 ∨ (24*g-2 ≤ d ∧ d ≤ 24*g)

variable {g : ℤ}

lemma marked {w : ℤ} (hw : 0 ≤ w) (ht : w < 24*g-2) : Mark g (loc g w) := by
  unfold Mark Run loc
  split
  · exact Or.inl (by omega)
  right
  split
  · exact Or.inl (by omega)
  right
  split
  · exact Or.inl (by omega)
  right
  split
  · exact Or.inl (by omega)
  right
  split
  · exact Or.inl (by omega)
  right
  omega

lemma loc_bounds {w : ℤ} (_hg : 1 ≤ g) (hw : 0 ≤ w) (ht : w < 24*g-2) :
    8*g ≤ loc g w ∧ loc g w < L g ∧ (w < 20*g-2 → loc g w ≤ 80*g-6) := by
  unfold loc L
  repeat' first | split | omega

lemma loc_inj (hg : 1 ≤ g) : Function.Injective (loc g) := by
  intro x y e
  unfold loc at e
  repeat' first | split at e | omega

lemma same {x y : ℤ} (_hg : 1 ≤ g) (hx : Mark g x) (hy : Mark g y) :
    ¬ Bad g (y-x) := by
  unfold Mark Run at hx hy
  unfold Bad
  rcases hx with h|h|h|h|h|h <;> rcases hy with k|k|k|k|k|k <;> omega

lemma adjacent {x y : ℤ} (_hg : 1 ≤ g) (hx : Mark g x) (hy : Mark g y) :
    ¬ Bad g (L g+y-x) := by
  unfold Mark Run at hx hy
  unfold Bad L
  rcases hx with h|h|h|h|h|h <;> rcases hy with k|k|k|k|k|k <;> omega

lemma seam {x y : ℤ} (_hg : 1 ≤ g) (hx : Mark g x) (hy : Mark g y) (ht : x ≤ 80*g-6) :
    ¬ Bad g (80*g-4+y-x) := by
  unfold Mark Run at hx hy
  unfold Bad
  rcases hx with h|h|h|h|h|h <;> rcases hy with k|k|k|k|k|k <;> omega

def full (g : ℤ) := Ico 0 (6*g-1) ×ˢ Ico 0 (24*g-2)
def tail (g : ℤ) := Ico (6*g-1) (6*g) ×ˢ Ico 0 (20*g-2)
def domain (g : ℤ) := full g ∪ tail g
def pos (g : ℤ) (v : ℤ × ℤ) := v.1*L g + loc g v.2
def lows (g : ℤ) := (domain g).image (pos g)

lemma valid {v : ℤ × ℤ} (hv : v ∈ domain g) :
    0 ≤ v.1 ∧ v.1 ≤ 6*g-1 ∧ 0 ≤ v.2 ∧ v.2 < 24*g-2 ∧
      (v.1 = 6*g-1 → v.2 < 20*g-2) := by
  simp only [domain,full,tail,mem_union,mem_product,mem_Ico] at hv
  omega

lemma prev {i j : ℤ} (hg : 1 ≤ g) (hj : i < j) : i * L g + L g ≤ j * L g := by
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by omega) (by unfold L; omega)

lemma pos_bounds {v : ℤ × ℤ} (hg : 1 ≤ g) (hv : v ∈ domain g) :
    0 ≤ pos g v ∧ pos g v < M g := by
  obtain ⟨hi,hj,hx,hy,ht⟩ := valid hv
  have hh := loc_bounds hg hx hy
  have hz := mul_nonneg hi (show 0 ≤ L g by unfold L; omega)
  unfold pos M
  by_cases h : v.1 = 6*g-1
  · rw [h]
    rw [h] at hz
    omega
  have := prev hg (show v.1 < 6*g-1 by omega)
  omega

lemma number (hg : 1 ≤ g) : ((lows g).card : ℤ) = 144*g^2-16*g := by
  have hinj : Set.InjOn (pos g) ↑(domain g) := by
    intro v hv w hw he
    obtain ⟨_,_,vx,vy,_⟩ := valid hv
    obtain ⟨_,_,wx,wy,_⟩ := valid hw
    have := loc_bounds hg vx vy
    have := loc_bounds hg wx wy
    unfold pos at he
    rcases lt_trichotomy v.1 w.1 with hl|he'|hl
    · have := prev hg hl
      omega
    · rw [he'] at he
      exact Prod.ext he' (loc_inj hg (by omega))
    · have := prev hg hl
      omega
  have hd : Disjoint (full g) (tail g) := by
    rw [disjoint_left]
    simp only [full,tail,mem_product,mem_Ico]
    omega
  rw [lows,card_image_of_injOn hinj,domain,card_union_of_disjoint hd]
  simp only [full,tail,card_product,Int.card_Ico,sub_zero,Int.natCast_add,Int.natCast_mul]
  repeat' rw [Int.toNat_of_nonneg (by omega)]
  ring

lemma inside {v w : ℤ × ℤ} (hg : 1 ≤ g) (hv : v ∈ domain g) (hw : w ∈ domain g) :
    ¬ Bad g (pos g w-pos g v) := by
  obtain ⟨_,_,vx,vy,_⟩ := valid hv
  obtain ⟨_,_,wx,wy,_⟩ := valid hw
  have hx := marked vx vy
  have hy := marked wx wy
  have hl := loc_bounds hg vx vy
  have hr := loc_bounds hg wx wy
  unfold pos
  by_cases h : w.1 = v.1
  · rw [h,add_sub_add_left_eq_sub]
    exact same hg hx hy
  by_cases h' : w.1 = v.1+1
  · rw [h',add_one_mul,add_assoc,add_sub_add_left_eq_sub]
    exact adjacent hg hx hy
  unfold Bad
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have := prev hg hlt
    omega
  have := prev hg (show v.1+1 < w.1 by omega)
  rw [add_one_mul] at this
  have : 24*g < L g := by unfold L; omega
  omega

lemma across {v w : ℤ × ℤ} (hg : 1 ≤ g) (hv : v ∈ domain g) (hw : w ∈ domain g) :
    ¬ Bad g (M g+pos g w-pos g v) := by
  obtain ⟨_,vj,vx,vy,vt⟩ := valid hv
  obtain ⟨wi,_,wx,wy,_⟩ := valid hw
  have hl := loc_bounds hg vx vy
  have hr := loc_bounds hg wx wy
  have hw' := pos_bounds hg hw
  have hv' := pos_bounds hg hv
  by_cases h : w.1 = 0
  · by_cases h' : v.1 = 6*g-1
    · have hs := seam hg (marked vx vy) (marked wx wy) (by omega)
      unfold M pos
      rw [h,h',zero_mul]
      unfold Bad at hs ⊢
      omega
    have := prev hg (show v.1 < 6*g-1 by omega)
    unfold M Bad pos at *
    omega
  have := prev hg (show 0 < w.1 by omega)
  rw [zero_mul] at this
  have : 24*g < L g := by unfold L; omega
  unfold pos Bad at *
  omega

lemma period_eq (g : ℤ) : M g = (24*g-1)^2 + 2*g := by unfold M L; ring

lemma apart {x y : ℤ} (hg : 1 ≤ g) (hx : x%M g ∈ lows g) (hy : y%M g ∈ lows g) :
    ¬ Bad g (y-x) := by
  intro hb
  obtain ⟨v,hv,hx⟩ := mem_image.mp hx
  obtain ⟨w,hw,hy⟩ := mem_image.mp hy
  have hp := pos_bounds hg hv
  have hr := pos_bounds hg hw
  have hm : 24*g < M g := by rw [period_eq]; nlinarith
  have hd : 0 < y-x ∧ y-x < M g := by unfold Bad at hb; omega
  have he : (pos g v+(y-x)) % M g = pos g w := by
    rw [hx,hy,Int.emod_add_emod,show x+(y-x) = y by omega]
  by_cases hh : pos g v+(y-x) < M g
  · rw [Int.emod_eq_of_lt (by omega) hh] at he
    exact inside hg hv hw (by rwa [show pos g w-pos g v = y-x by omega])
  rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)] at he
  exact across hg hv hw (by rwa [show M g+pos g w-pos g v = y-x by omega])

lemma separated {p r : Point} (hg : 1 ≤ g) (hp : coord (24*g-1) p%M g ∈ lows g)
    (hr : coord (24*g-1) r%M g ∈ lows g) (hd : p ≠ r) : 1 < distance p r := by
  by_contra! bad
  obtain ⟨hx,hy⟩ := max_le_iff.mp bad
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  have h₁ := apart hg hp hr
  have h₂ := apart hg hr hp
  unfold coord Bad at h₁ h₂
  have hy' : p.2 = r.2 := by
    by_contra! h
    rcases (show p.2 = r.2+1 ∨ r.2 = p.2+1 by omega) with he|he
    · apply h₁
      right
      rw [he]
      constructor <;> linarith
    · apply h₂
      right
      rw [he]
      constructor <;> linarith
  rw [hy'] at h₁ h₂
  exact hd (Prod.ext (by omega) hy')

end Six

open Six in
theorem bonus {g : ℤ} (hg : 1 ≤ g) :
    ∃ C : ℕ, Packs (24*g-2) C ∧ conjectured (24*g-2) - C = g := by
  have hm := period_eq g
  have hp : 0 ≤ M g := by rw [hm]; nlinarith
  have hsub : lows g ⊆ Finset.Ico 0 (M g) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ico.mpr (pos_bounds hg hv)
  have he := Finset.card_sdiff_add_card_eq_card hsub
  rw [Int.card_Ico,sub_zero] at he
  obtain ⟨C,hc,ht⟩ := rank_bound (q := 24*g-1) (M := M g) (lows g)
    (by omega) (by rw [hm,pow_two]; omega) (separated hg)
  rw [show 24*g-1-1 = 24*g-2 by omega] at hc
  have hd : (M g-(24*g-1)^2)/2 = g := by rw [hm]; omega
  rw [hd] at ht
  have hn := number hg
  have hr : (C:ℤ) = 1 + M g - (144*g^2-16*g) - g := by omega
  have e : 3*(24*g-2)^2 + 7*(24*g-2) + 8 + 3 = 4*(C:ℤ)+4*g+1 := by
    rw [hr,hm]
    ring
  exact ⟨C,hc,by unfold conjectured; rw [e]; omega⟩

end Diagonal.Rank

#print axioms Diagonal.Rank.bonus
