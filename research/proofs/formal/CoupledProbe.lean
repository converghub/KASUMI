import CoupledCoexist

/-! Point thermometry in the all-positive family. All rates in the first
two populations, and the sum of the last two viscosities, are fixed. -/
noncomputable section
namespace Kasumi.Coupled.Probe
open Coexist Balance
open Crossing (Profile Params)

def location : Label := .inr (.inr (.inr false))
def reading (f : Profile) (p : Params) (B u : ℝ) (z : X) :=
  ((side f p B u true).phase location).θ z

def lower (l t δ y : ℝ) := max l ((y-δ-1)/t)
def upper (r t δ y : ℝ) := min r ((y+δ-1)/t)
def center (l r t δ y : ℝ) := (lower l t δ y + upper r t δ y)/2

variable (f : Profile) (p : Params) {B l r δ y u : ℝ} {z : X}

theorem interval (ht : 0 < z 0) :
    (u ∈ Set.Icc l r ∧ |y - reading f p B u z| ≤ δ) ↔
    u ∈ Set.Icc (lower l (z 0) δ y) (upper r (z 0) δ y) := by
  change (u ∈ Set.Icc l r ∧ |y - (1 + u * z 0)| ≤ δ) ↔ _
  rw [Set.mem_Icc,Set.mem_Icc,lower,upper,max_le_iff,le_min_iff,div_le_iff₀ ht,
    le_div_iff₀ ht,abs_le]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,by linarith⟩,b,by linarith⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c⟩,by constructor <;> linarith⟩

theorem attainable (ht : 0 < z 0) (hl : 0 < l) (hr : r < B)
    (h : u ∈ Set.Icc l r) (hy : |y - reading f p B u z| ≤ δ) :
    let a := lower l (z 0) δ y
    let b := upper r (z 0) δ y
    let w := center l r (z 0) δ y
    Valid (column f p B w) ∧ Closed (result f p B w) ∧
    (∀ i, 0 < heats (result f p B w) i) ∧
    (w ∈ Set.Icc l r ∧ |y - reading f p B w z| ≤ δ) ∧
    (∀ i, |heats (result f p B w) i - heats (result f p B u) i| ≤ b-a) ∧
    b-a ≤ min (r-l) (2*δ / z 0) := by
  intro a b w
  have m : u ∈ Set.Icc a b := (interval f p ht).mp ⟨h,hy⟩
  have mid : w ∈ Set.Icc a b := by
    change (a+b)/2 ∈ Set.Icc a b
    constructor <;> linarith only [m.1,m.2]
  have ok := (interval f p (B := B) ht).mpr mid
  have hz := all_positive f p (show w ∈ Set.Ioo 0 B from
    ⟨hl.trans_le ok.1.1,ok.1.2.trans_lt hr⟩)
  refine ⟨hz.1,hz.2.1,hz.2.2,ok,fun i => (gap f p B w u i).trans ?_,le_min ?_ ?_⟩
  · have mw : |w-u| ≤ (b-a)/2 := by
      change |(a+b)/2-u| ≤ _
      rw [abs_le]
      constructor <;> linarith only [m.1,m.2]
    linarith only [mw]
  · exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
  · refine (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans ?_
    rw [←sub_div]
    apply le_of_eq
    ring

theorem minimax (ht : 0 < z 0) (hl : 0 < l) (hr : r < B) (h : l ≤ r)
    (hd : 0 ≤ δ) (R : ℝ) :
    (∃ estimate : Observation → ℝ → Fin 5 → ℝ, ∀ u ∈ Set.Icc l r, ∀ y,
      |y - reading f p B u z| ≤ δ → ∀ i,
      |estimate (observe f p B u) y i - heats (result f p B u) i| ≤ R) ↔
    min (r-l) (2*δ / z 0) ≤ R := by
  constructor
  · rintro ⟨predict,hp⟩
    let d := min (r-l) (2*δ / z 0)
    have a : 0 ≤ d := le_min (sub_nonneg.mpr h) (div_nonneg (by positivity) ht.le)
    have b : d ≤ r-l := min_le_left _ _
    have c : d * z 0 ≤ 2*δ := (le_div_iff₀ ht).mp (min_le_right _ _)
    have e := mul_nonneg a ht.le
    let y := 1 + (l+d/2) * z 0
    have m : |y - reading f p B l z| ≤ δ := by
      change |1 + (l+d/2) * z 0 - (1+l*z 0)| ≤ δ
      rw [abs_le]
      constructor <;> linarith only [c,e]
    have n : |y - reading f p B (l+d) z| ≤ δ := by
      change |1 + (l+d/2) * z 0 - (1+(l+d)*z 0)| ≤ δ
      rw [abs_le]
      constructor <;> linarith only [c,e]
    have s : |predict (observe f p B l) y 2 - (result f p B l).fluid| ≤ R :=
      hp l ⟨le_rfl,h⟩ y m 2
    have t : |predict (observe f p B (l+d)) y 2 - (result f p B (l+d)).fluid| ≤ R :=
      hp (l+d) ⟨by linarith only [a],by linarith only [b]⟩ y n 2
    rw [(volumes f p B l).1] at s
    rw [identical f p B (l+d) l,(volumes f p B (l+d)).1] at t
    change d ≤ R
    linarith only [abs_le.mp s,abs_le.mp t]
  · intro hR
    refine ⟨fun _ y => heats (result f p B (center l r (z 0) δ y)),fun u hu y hy i => ?_⟩
    have k := (attainable f p ht hl hr hu hy).2.2.2.2
    exact (k.1 i).trans (k.2.trans hR)

end Kasumi.Coupled.Probe
#print axioms Kasumi.Coupled.Probe.interval
#print axioms Kasumi.Coupled.Probe.attainable
#print axioms Kasumi.Coupled.Probe.minimax
