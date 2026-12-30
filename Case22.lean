import Rank

/-!
# A separate periodic mask at radius 22

C. T. Terrapin

There are five full copies of a length-91 word, followed by its first
76 entries. The separation check includes shifts crossing the seam.
-/

namespace Diagonal.Rank

namespace Mask22

open Finset

def mark (z : ℤ) : Prop :=
  z%91 ∈ ([8,10,12,14,24,26,28,39,41,43,45,53,55,57,59,70,72,74,84,86,88,90] : List ℤ)

instance (z : ℤ) : Decidable (mark z) := by unfold mark; infer_instance

def lows := (Ico (0:ℤ) 531).filter mark

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem number : lows.card = 128 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem shifts : ∀ i : Fin 531, mark i.val →
    ¬ mark ((i.val+1:ℤ)%531) ∧ ¬ mark ((i.val+22:ℤ)%531) ∧
    ¬ mark ((i.val+23:ℤ)%531) ∧ ¬ mark ((i.val+24:ℤ)%531) := by decide +kernel

lemma apart {x y : ℤ} (hx : x%531 ∈ lows) (hy : y%531 ∈ lows) :
    y-x ≠ 1 ∧ y-x ≠ 22 ∧ y-x ≠ 23 ∧ y-x ≠ 24 := by
  have hc := (mem_filter.mp hx).2
  have hd := (mem_filter.mp hy).2
  let i : Fin 531 := ⟨(x%531).toNat,by omega⟩
  have he : (i.val:ℤ) = x%531 := by unfold i; simp only; omega
  have hh := shifts i
  rw [he] at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh hc
  exact ⟨fun h => h₁ (by rwa [show (x%531+1)%531 = y%531 by omega]),
         fun h => h₂ (by rwa [show (x%531+22)%531 = y%531 by omega]),
         fun h => h₃ (by rwa [show (x%531+23)%531 = y%531 by omega]),
         fun h => h₄ (by rwa [show (x%531+24)%531 = y%531 by omega])⟩

lemma separated {p r : Point} (hp : coord 23 p%531 ∈ lows) (hr : coord 23 r%531 ∈ lows)
    (hd : p ≠ r) : 1 < distance p r := by
  by_contra! bad
  obtain ⟨hx,hy⟩ := max_le_iff.mp bad
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  have h₁ := apart hp hr
  have h₂ := apart hr hp
  unfold coord at h₁ h₂
  exact hd (Prod.ext (by omega) (by omega))

end Mask22

theorem case22 : Packs 22 403 ∧ conjectured 22 = 404 := by
  have h := rank_bound Mask22.lows (q:=23) (M:=531) (by decide) (by decide) Mask22.separated
  obtain ⟨C,hc,he⟩ := h
  have he' := Finset.card_sdiff_add_card_eq_card
    (show Mask22.lows ⊆ Finset.Ico (0:ℤ) 531 from Finset.filter_subset _ _)
  rw [Mask22.number,Int.card_Ico] at he'
  rw [show (531-(23:ℤ)^2)/2 = 1 by decide] at he
  have hC : C = 403 := by omega
  subst C
  exact ⟨hc,by decide⟩

end Diagonal.Rank

#print axioms Diagonal.Rank.case22
