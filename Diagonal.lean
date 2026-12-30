import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing the infinite diagonal grid

C. T. Terrapin

This file constructs colorings of the whole integer plane. The Chebyshev
metric is the king-move distance. In the palette `Fin C`, zero is the
distinguished low color and the other colors have the common radius k.
-/

namespace Diagonal

abbrev Point := ℤ × ℤ

def distance (p r : Point) : ℤ := max |p.1 - r.1| |p.2 - r.2|

def Packs (k : ℤ) (C : ℕ) : Prop :=
  ∃ f : Point → Fin C, ∀ p r, p ≠ r → f p = f r →
    (if (f p).val = 0 then (1 : ℤ) else k) < distance p r

/-- Ceiling of (3k² + 7k + 8)/4 from Kittipassorn and Suriya, Conjecture 5. -/
def conjectured (k : ℤ) : ℤ := (3*k^2 + 7*k + 8 + 3) / 4

/-- The linear coordinate used before taking residues. -/
def coord (q : ℤ) (p : Point) : ℤ := p.1 - q*p.2

private lemma small_multiple {a d : ℤ} (ha : 0 < a)
    (dv : a ∣ d) (l : -a < d) (u : d < a) : d = 0 := by
  obtain ⟨z, rfl⟩ := dv
  have hz : z = 0 := by
    by_cases h : z ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left h ha.le
      linarith
    by_cases h' : 1 ≤ z
    · have := Int.mul_le_mul_of_nonneg_left h' ha.le
      linarith
    omega
  rw [hz, mul_zero]

private lemma digits {a d e x y : ℤ} (ha : 0 < a)
    (hd : 0 ≤ d) (hD : d < a) (he : 0 ≤ e) (hE : e < a)
    (h : d + a*x = e + a*y) : d = e ∧ x = y := by
  have hde : d = e := by
    have : a ∣ d - e := ⟨y - x, by linarith⟩
    have := small_multiple ha this (by omega) (by omega)
    omega
  exact ⟨hde, mul_left_cancel₀ ha.ne' (by omega)⟩

/-- The high colors are separated as soon as the modulus is at least q². -/
theorem high_separation {q M : ℤ} (hq : 0 < q) (hM : q*q ≤ M)
    {p r : Point} (he : coord q p % M = coord q r % M) (hd : p ≠ r) :
    q - 1 < distance p r := by
  by_contra! bad
  obtain ⟨hx, hy⟩ := max_le_iff.mp bad
  obtain ⟨xl, xu⟩ := abs_le.mp hx
  obtain ⟨yl, yu⟩ := abs_le.mp hy
  have h1 := mul_le_mul_of_nonneg_left yl hq.le
  have h2 := mul_le_mul_of_nonneg_left yu hq.le
  have dv := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  have zero := small_multiple (lt_of_lt_of_le (mul_pos hq hq) hM) dv
    (by unfold coord; linarith) (by unfold coord; linarith)
  unfold coord at zero
  have dx := small_multiple hq (d := p.1 - r.1)
    ⟨p.2 - r.2, by linarith⟩ (by omega) (by omega)
  exact hd (Prod.ext (by omega) (mul_left_cancel₀ hq.ne' (by omega)))

/-- A block contains c rows of length 4b, followed by one extra residue. -/
def block (b c : ℤ) : ℤ := 4*b*c + 1

/-- Low residues have the form 2i + 4bj with 0 ≤ i < b and 0 ≤ j < c. -/
def Low (b c z : ℤ) : Prop :=
  ∃ i j : ℤ, 0 ≤ i ∧ i < b ∧ 0 ≤ j ∧ j < c ∧ z = 2*i + 4*b*j

private lemma low_bound {b c z : ℤ} (hb : 0 < b) (h : Low b c z) :
    0 ≤ z ∧ z ≤ block b c - 2*b - 3 := by
  obtain ⟨i, j, il, iu, jl, ju, rfl⟩ := h
  have := mul_le_mul_of_nonneg_left (show j ≤ c - 1 by omega) hb.le
  have := mul_nonneg hb.le jl
  unfold block
  constructor <;> linarith

/-- The low residues avoid all eight king moves. -/
theorem low_separation {b c q : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hq : q = block b c - 2*b) {p r : Point}
    (hp : Low b c (coord q p % block b c))
    (hr : Low b c (coord q r % block b c)) (hd : p ≠ r) :
    1 < distance p r := by
  by_contra! bad
  obtain ⟨hx, hy⟩ := max_le_iff.mp bad
  obtain ⟨xl, xu⟩ := abs_le.mp hx
  obtain ⟨yl, yu⟩ := abs_le.mp hy
  have h1 := mul_le_mul_of_nonneg_left yl hb.le
  have h2 := mul_le_mul_of_nonneg_left yu hb.le
  have Npos : 0 < block b c := by unfold block; linarith [mul_pos hb hc]
  obtain ⟨pl, pu⟩ := low_bound hb hp
  obtain ⟨rl, ru⟩ := low_bound hb hr
  let N := block b c
  let P := coord q p % N
  let R := coord q r % N
  have dv : N ∣ P - R - (p.1-r.1 + 2*b*(p.2-r.2)) := by
    refine ⟨coord q r / N - coord q p / N - (p.2-r.2), ?_⟩
    dsimp [P, R]
    rw [Int.emod_def, Int.emod_def]
    unfold coord
    change q = N - 2*b at hq
    rw [hq]
    ring
  have eq := small_multiple Npos dv (by dsimp [P, R, N]; linarith)
    (by dsimp [P, R, N]; linarith)
  obtain ⟨i,j,il,iu,_,_,hp'⟩ := hp
  obtain ⟨i',j',il',iu',_,_,hr'⟩ := hr
  change P = _ at hp'
  change R = _ at hr'
  have di := small_multiple (show 0 < 2*b by omega) (d := 2*i-2*i'-(p.1-r.1))
    ⟨p.2-r.2-2*(j-j'), by linarith⟩ (by omega) (by omega)
  have dj : 2*j-2*j' = p.2-r.2 := mul_left_cancel₀ hb.ne' (by linarith)
  exact hd (Prod.ext (by omega) (by omega))

/-! ## Compressing the high palette

Deleting every even residue in the first half of a row leaves 3b high
residues. The extra residue in the block always receives a high color.
-/

private def shrink (b s : ℤ) : ℤ :=
  if s < 2*b then s/2 else s-b

private def width (b c : ℤ) : ℤ := 3*b*c + 1

private def rank (b z : ℤ) : ℤ :=
  shrink b (z % (4*b)) + (3*b)*(z/(4*b))

private abbrev detected (b c z : ℤ) : Prop :=
  z/(4*b) < c ∧ z % (4*b) < 2*b ∧ z % (4*b) % 2 = 0

private lemma row_bounds {b z : ℤ} (hb : 0 < b) :
    0 ≤ shrink b (z % (4*b)) ∧ shrink b (z % (4*b)) < 3*b := by
  have h := Int.emod_nonneg z (show 4*b ≠ 0 by omega)
  have h' := Int.emod_lt_of_pos z (show 0 < 4*b by omega)
  unfold shrink
  split <;> omega

private lemma rank_bounds {b c z : ℤ} (hb : 0 < b)
    (hz : 0 ≤ z) (hut : z < block b c) :
    0 ≤ rank b z ∧ rank b z < width b c := by
  have hm : 0 < 4*b := by omega
  have h := Int.emod_add_ediv z (4*b)
  have h' := Int.emod_nonneg z hm.ne'
  have hj := Int.ediv_nonneg hz hm.le
  have htop : z/(4*b) < c+1 :=
    (Int.ediv_lt_iff_lt_mul hm).mpr (by unfold block at hut; linarith)
  obtain ⟨hlo,hhi⟩ := row_bounds (z := z) hb
  unfold rank width
  constructor
  · exact add_nonneg hlo (mul_nonneg (by omega) hj)
  · by_cases hlast : z/(4*b) = c
    · rw [hlast] at h ⊢
      unfold block at hut
      have he : z % (4*b) = 0 := by omega
      rw [he]
      unfold shrink
      split <;> omega
    · have hle := mul_le_mul_of_nonneg_left (show z/(4*b) ≤ c-1 by omega) hb.le
      linarith

private lemma rank_inj {b c z w : ℤ} (hb : 0 < b)
    (hu : z < block b c) (hu' : w < block b c)
    (hz : ¬ detected b c z) (hw : ¬ detected b c w)
    (he : rank b z = rank b w) : z = w := by
  obtain ⟨hl, hh⟩ := row_bounds (z := z) hb
  obtain ⟨hl', hh'⟩ := row_bounds (z := w) hb
  unfold rank at he
  obtain ⟨hs,hj⟩ := digits (by omega) hl hh hl' hh' he
  have h := Int.emod_add_ediv z (4*b)
  have h' := Int.emod_add_ediv w (4*b)
  rw [hj] at h
  by_cases hlast : w/(4*b) < c
  · unfold detected at hz hw
    unfold shrink at hs
    split at hs <;> split at hs <;> omega
  · have ht := mul_le_mul_of_nonneg_left (show c ≤ w/(4*b) by omega) hb.le
    have lo := Int.emod_nonneg z (show 4*b ≠ 0 by omega)
    have lo' := Int.emod_nonneg w (show 4*b ≠ 0 by omega)
    unfold block at hu hu'
    linarith

private lemma detected_low {b c z : ℤ} (hb : 0 < b)
    (hz : 0 ≤ z) (hd : detected b c z) : Low b c z := by
  have h₁ := Int.emod_nonneg z (show 4*b ≠ 0 by omega)
  have h₂ := Int.ediv_nonneg hz (show 0 ≤ 4*b by omega)
  have h₃ := Int.emod_add_ediv z (4*b)
  unfold detected at hd
  exact ⟨z % (4*b) / 2, z / (4*b), by omega, by omega, h₂, hd.1, by omega⟩

/-- Number of colors when h blocks form one period. -/
def count (b c h : ℤ) : ℤ := 1 + (3*b*c + 1)*h

/-- The coloring written with integer labels starting at zero. -/
def label (b c q h : ℤ) (p : Point) : ℤ :=
  let N := block b c
  let z := coord q p % (N*h)
  if detected b c (z % N) then 0
  else 1 + (rank b (z % N) + width b c * (z/N))

private lemma block_pos {b c : ℤ} (hb : 0 < b) (hc : 0 < c) : 0 < block b c := by
  unfold block
  linarith [mul_pos hb hc]

private lemma width_pos {b c : ℤ} (hb : 0 < b) (hc : 0 < c) : 0 < width b c := by
  unfold width
  linarith [mul_pos hb hc]

private lemma raw_bounds {b c q h : ℤ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (p : Point) :
    let N := block b c
    let z := coord q p % (N*h)
    0 ≤ rank b (z % N) + width b c * (z/N) ∧
      rank b (z % N) + width b c * (z/N) < width b c * h := by
  intro N z
  have hn : 0 < N := block_pos hb hc
  have wp := width_pos hb hc
  have hz : 0 ≤ z := Int.emod_nonneg _ (mul_pos hn hh).ne'
  have hus : z < N*h := Int.emod_lt_of_pos _ (mul_pos hn hh)
  have hq := Int.ediv_nonneg hz hn.le
  have hu : z / N < h := (Int.ediv_lt_iff_lt_mul hn).mpr (by rw [mul_comm]; exact hus)
  have hl := mul_nonneg wp.le hq
  have hx := mul_le_mul_of_nonneg_left (show z/N ≤ h-1 by omega) wp.le
  obtain ⟨h₁,h₂⟩ := rank_bounds hb (Int.emod_nonneg z hn.ne') (Int.emod_lt_of_pos z hn)
  rw [mul_sub, mul_one] at hx
  constructor <;> omega

private lemma label_bounds {b c q h : ℤ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (p : Point) : 0 ≤ label b c q h p ∧ label b c q h p < count b c h := by
  have h₁ := raw_bounds (q := q) hb hc hh p
  have h₂ := mul_pos (width_pos hb hc) hh
  change 0 ≤ label b c q h p ∧ label b c q h p < 1 + width b c * h
  unfold label
  dsimp only at h₁ ⊢
  split <;> omega

private lemma label_low {b c q h : ℤ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    {p : Point} (he : label b c q h p = 0) : Low b c (coord q p % block b c) := by
  have hn := block_pos hb hc
  have h₁ := raw_bounds (q := q) hb hc hh p
  unfold label at he
  dsimp only at h₁ he
  split at he
  · rename_i ht
    rw [Int.emod_emod_of_dvd _ (dvd_mul_right (block b c) h)] at ht
    exact detected_low hb (Int.emod_nonneg _ hn.ne') ht
  · omega

private lemma label_high {b c q h : ℤ} (hb : 0 < b) (hc : 0 < c)
    {p r : Point} (hnz : label b c q h p ≠ 0)
    (he : label b c q h p = label b c q h r) :
    coord q p % (block b c*h) = coord q r % (block b c*h) := by
  let N := block b c
  let x := coord q p % (N*h)
  let y := coord q r % (N*h)
  have hn := block_pos hb hc
  have hw := width_pos hb hc
  have hnz' := he ▸ hnz
  have hp : ¬detected b c (x % N) := fun e => hnz (if_pos e)
  have hr : ¬detected b c (y % N) := fun e => hnz' (if_pos e)
  have H : rank b (x%N) + width b c * (x/N) =
      rank b (y%N) + width b c * (y/N) := by
    unfold label at he
    dsimp only at he
    rw [if_neg hp, if_neg hr] at he
    exact add_left_cancel he
  obtain ⟨xl,xu⟩ := rank_bounds hb (Int.emod_nonneg x hn.ne') (Int.emod_lt_of_pos x hn)
  obtain ⟨yl,yu⟩ := rank_bounds hb (Int.emod_nonneg y hn.ne') (Int.emod_lt_of_pos y hn)
  obtain ⟨hm,hd⟩ := digits hw xl xu yl yu H
  have hx := rank_inj hb (Int.emod_lt_of_pos x hn) (Int.emod_lt_of_pos y hn) hp hr hm
  have e := Int.emod_add_ediv x N
  rw [hx,hd,Int.emod_add_ediv] at e
  exact e.symm

/-- The construction as a function to a finite palette. -/
def coloring (b c q h : ℤ) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (p : Point) : Fin (count b c h).toNat :=
  ⟨(label b c q h p).toNat, by
    obtain ⟨hl,hu⟩ := label_bounds (q := q) hb hc hh p
    omega⟩

private lemma coloring_val {b c q h : ℤ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (p : Point) : ((coloring b c q h hb hc hh p).val : ℤ) = label b c q h p :=
  Int.toNat_of_nonneg (label_bounds hb hc hh p).1

/-- A general packing criterion. The construction may use any number
of blocks large enough for separation of the high colors. -/
theorem packing {b c q h : ℤ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hqpos : 0 < q) (hq : q = block b c - 2*b) (cap : q*q ≤ block b c * h) :
    Packs (q-1) (count b c h).toNat := by
  refine ⟨coloring b c q h hb hc hh, ?_⟩
  intro p r hd he
  have ep := coloring_val (q := q) hb hc hh p
  have er := coloring_val (q := q) hb hc hh r
  have ee : label b c q h p = label b c q h r := by rw [← ep, ← er, he]
  split
  · exact low_separation hb hc hq (label_low hb hc hh (by omega))
      (label_low hb hc hh (by omega)) hd
  · exact high_separation hqpos cap (label_high hb hc (by omega) ee) hd

/-! ## The infinite family

Write m = 2c, a = mt and b = a/2. The parameters are
N = tm² + 1, k = tm(m−1), q = k+1 and h = t(m−1)² + 1.
Then Nh = q² + t, leaving precisely t spare residues.
-/

def radius (c t : ℤ) : ℤ := t*(2*c)*(2*c-1)

def blocks (c t : ℤ) : ℤ := t*(2*c-1)^2 + 1

def colors (c t : ℤ) : ℤ := count (c*t) c (blocks c t)

/-- The full family of upper bounds, including cases where the bound
does not beat the conjecture. -/
theorem family {c t : ℤ} (hc : 1 ≤ c) (ht : 1 ≤ t) :
    Packs (radius c t) (colors c t).toNat := by
  have hc' : 0 < c := by omega
  have ht' : 0 < t := by omega
  have hh : 0 < blocks c t := by
    unfold blocks
    linarith [mul_nonneg ht'.le (sq_nonneg (2*c-1))]
  have hq : 0 < radius c t + 1 := by
    unfold radius
    linarith [mul_pos (mul_pos ht' (show 0 < 2*c by omega)) (show 0 < 2*c-1 by omega)]
  have hfac : block (c*t) c * blocks c t = (radius c t + 1)*(radius c t + 1) + t := by
    unfold block blocks radius
    ring
  have h := packing (mul_pos hc' ht') hc' hh hq
    (by unfold block radius; ring) (by omega)
  rwa [add_sub_cancel_right] at h

/-- Exact difference between the proposed value and the palette size,
expressed as ceiling(t(m−4)/4). -/
theorem difference (c t : ℤ) :
    conjectured (radius c t) - colors c t = (t*(2*c-4) + 3)/4 := by
  have h : 3*(radius c t)^2 + 7*(radius c t) + 8 + 3 =
      (t*(2*c-4)+3) + 4 * colors c t := by
    unfold radius colors count blocks
    ring
  unfold conjectured
  omega

/-- Every t ≥ 1 and even m = 2c ≥ 6 refutes the conjectured formula
at the even radius k = tm(m−1). -/
theorem counterexamples {c t : ℤ} (hc : 3 ≤ c) (ht : 1 ≤ t) :
    8 ≤ radius c t ∧ 2 ∣ radius c t ∧
    Packs (radius c t) (colors c t).toNat ∧
    ((colors c t).toNat : ℤ) < conjectured (radius c t) := by
  have ha : 0 < c := by omega
  have hb : 0 < t := by omega
  have h0 : 0 < colors c t := by
    have w := width_pos (mul_pos ha hb) ha
    have b0 : 0 < blocks c t := by
      unfold blocks
      linarith [mul_nonneg hb.le (sq_nonneg (2*c-1))]
    change 0 < 1 + width (c*t) c * blocks c t
    linarith [mul_pos w b0]
  refine ⟨?_, ?_, family (by omega) ht, ?_⟩
  · unfold radius
    have a1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*c by omega)
    have a2 := mul_le_mul_of_nonneg_right (show 6 ≤ t*(2*c) by linarith)
      (show 0 ≤ 2*c-1 by omega)
    linarith
  · exact ⟨t*c*(2*c-1), by unfold radius; ring⟩
  · rw [Int.toNat_of_nonneg h0.le]
    have d := difference c t
    have hpos := mul_pos hb (show 0 < 2*c-4 by omega)
    omega

/-- At k = 30 the formula predicts 730, but 729 colors suffice. -/
theorem case30 : Packs 30 729 ∧ conjectured 30 = 730 :=
  ⟨family (c := 3) (t := 1) (by decide) (by decide), by decide⟩

/-- Along the progression k = 56t the saving is exactly t. -/
theorem progression {t : ℤ} (ht : 1 ≤ t) :
    Packs (56*t) (colors 4 t).toNat ∧
    conjectured (56*t) - colors 4 t = t := by
  have e : 56*t = radius 4 t := by unfold radius; ring
  rw [e]
  exact ⟨family (by decide) ht, by rw [difference]; omega⟩

end Diagonal

#print axioms Diagonal.counterexamples
#print axioms Diagonal.case30
#print axioms Diagonal.progression
