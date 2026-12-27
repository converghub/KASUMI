import LobeDigital

/-! All degrees can share one bracket on the unknown critical pressure fraction. The width is at most two to the negative iteration count. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
variable {hi : I.ok=true} {p : ℚ} {Z : ℚ × ℚ}
variable (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)

def need (p : ℚ) : ℚ := 32*I.time*heatGap (I.n+2) I.B (I.D*p)
def before (p : ℚ) := decide (need I p≤R₀)
def bounds (k : ℕ) := Compact.find (before I R₀) 1 k

theorem at_fraction (hi : I.ok=true) (hp : 0≤p) (hu : p≤1) :
    (need I p:ℝ)=rateGoal (domain I hi) (I.n+2) I.time
      ((domain I hi).lo+((domain I hi).hi-(domain I hi).lo)*p) := by
  let a := domain I hi
  have hx : 0≤(p:ℝ) := by exact_mod_cast hp
  have hy : (p:ℝ)≤1 := by exact_mod_cast hu
  have hw := sub_nonneg.mpr a.valid
  have ha : Admits a (a.lo+(a.hi-a.lo)*p) := ⟨le_add_of_nonneg_right
    (mul_nonneg hw hx),by linarith only [mul_le_of_le_one_right hw hy]⟩
  obtain ⟨hb,hd,_,_⟩ := data I hi
  rw [need,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,rational_gap,Rat.cast_mul,hb,hd,
    rateGoal,axis,cutoff_value (by omega) ha,depthOf]
  dsimp only [a]
  ring_nf

include h
theorem rational_oracle : Compact.Oracle 1 (percent (domain I hi) v) (before I R₀) := by
  intro z hz h₁
  let a := domain I hi
  have hx : 0≤(z:ℝ) := by exact_mod_cast hz
  have hy : (z:ℝ)≤1 := by exact_mod_cast h₁
  have hw := sub_pos.mpr (h.left.trans h.right)
  have ha : Admits a (a.lo+(a.hi-a.lo)*z) := ⟨le_add_of_nonneg_right
    (mul_nonneg hw.le hx),by linarith only [mul_le_of_le_one_right hw.le hy]⟩
  rw [before,decide_eq_true_eq,←Rat.cast_le (K:=ℝ),at_fraction I hi hz h₁,h.target,rateGoal,rateGoal,
    mul_le_mul_iff_of_pos_left (mul_pos (by norm_num) h.time),
    (Transfer.growing h.order a).le_iff_le ha ⟨h.left.le,h.right.le⟩,percent,le_div_iff₀ hw]
  change a.lo+(a.hi-a.lo)*(z:ℝ)≤v ↔ (z:ℝ)*(a.hi-a.lo)≤v-a.lo
  constructor <;> intro hh <;> linarith only [hh]

theorem coverage (k : ℕ) : Compact.Fits 1 (percent (domain I hi) v) k (bounds I R₀ k) := by
  obtain ⟨hx,hy⟩ := relative_width h.left h.right
  exact Compact.fits ⟨hx.le,by simpa using hy.le⟩ (rational_oracle I R₀ h) k

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.at_fraction
#print axioms Kasumi.Buried.Moment.Higher.Optic.rational_oracle
#print axioms Kasumi.Buried.Moment.Higher.Optic.coverage
