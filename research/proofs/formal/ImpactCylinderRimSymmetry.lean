import ImpactCylinderRimExchange

/-! The whole chamber misses the odd part of the power. Two adjacent half
chambers recover both transverse components, with no velocity sensor. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

variable {r c} {T a b : ℝ}

theorem root_center (c : Arc) : root c 0 = c.R := by
  simp [root,Real.sqrt_sq c.radius.le]

theorem root_even (c : Arc) (z : ℝ) : root c (-z) = root c z := by simp [root]

theorem root_outer (c : Arc) : c.R/2 < root c (c.R/2) := by
  unfold root
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [sq_pos_of_pos c.radius]

theorem root_lower (c : Arc) {z : ℝ} (hz : |z| ≤ c.R/2) :
    root c (c.R/2) ≤ root c z := by
  apply Real.sqrt_le_sqrt
  rw [sub_le_sub_iff_left,sq_le_sq,abs_of_pos (half_pos c.radius)]
  exact hz

theorem root_upper (c : Arc) (z : ℝ) : root c z ≤ c.R :=
  Real.sqrt_le_iff.mpr ⟨c.radius.le,sub_le_self _ (sq_nonneg _)⟩

theorem root_strict (c : Arc) {z : ℝ} (hz : z ≠ 0) : root c z < c.R := by
  exact (Real.sqrt_lt' c.radius).mpr (sub_lt_self _ (sq_pos_of_ne_zero hz))

theorem wide (c : Arc) : Band c (-(c.R/2)) (c.R/2) :=
  ⟨le_rfl,le_rfl,by linarith [c.radius]⟩

theorem left_band (c : Arc) : Band c (-(c.R/2)) 0 :=
  ⟨le_rfl,(half_pos c.radius).le,neg_lt_zero.mpr (half_pos c.radius)⟩

theorem right_band (c : Arc) : Band c 0 (c.R/2) :=
  ⟨(neg_lt_zero.mpr (half_pos c.radius)).le,le_rfl,half_pos c.radius⟩

def mainGain (c : Arc) (T : ℝ) := 2*T*c.σ
def sideGain (c : Arc) (T : ℝ) := 4*T*Rim.gap c * (c.R - root c (c.R/2))

theorem gains (c : Arc) (hT : 0 < T) : 0 < sideGain c T ∧ sideGain c T < mainGain c T := by
  have he : mainGain c T = 4*T*Rim.gap c * (c.R/2) := by
    unfold mainGain Rim.gap
    have h := c.radius
    field_simp
    ring
  rw [he,sideGain]
  have hf : 0 < 4*T*Rim.gap c := mul_pos (by positivity) (Rim.gap_pos c)
  exact ⟨mul_pos hf (sub_pos.mpr (root_strict c (half_pos c.radius).ne')),
    mul_lt_mul_of_pos_left (by linarith [root_outer c]) hf⟩

theorem full_transfer (c : Arc) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    let F := flux r f c v T (-(c.R/2)) (c.R/2)
    F .mass = 0 ∧ F (.impulse 0) = 0 ∧ F (.impulse 1) = 4*T*c.σ ∧
    F (.impulse 2) = 0 ∧ F .energy = 4*T*c.σ*v 1 := by
  obtain ⟨hm,hp,he⟩ := net_transfer f v (wide c) hT ht
  dsimp only
  simp only [hm,hp,he,bandWork,root_even,sub_self,mul_zero,add_zero,Rim.gap]
  simp +decide [Surface.step,Pi.single_apply]
  have h := c.radius
  constructor <;> field_simp <;> ring

def leftFlux (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T : ℝ) :=
  flux r f c v T (-(c.R/2)) 0 .energy
def rightFlux (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T : ℝ) :=
  flux r f c v T 0 (c.R/2) .energy

theorem half_transfer (c : Arc) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    leftFlux r f c v T = mainGain c T * v 1 + sideGain c T * v 2 ∧
    rightFlux r f c v T = mainGain c T * v 1 - sideGain c T * v 2 := by
  rw [leftFlux,rightFlux,(net_transfer f v (left_band c) hT ht).2.2,
    (net_transfer f v (right_band c) hT ht).2.2]
  simp only [bandWork,root_even,root_center,mainGain,sideGain,Rim.gap]
  have h := c.radius
  constructor <;> field_simp <;> ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.root_center
#print axioms Kasumi.Impact.Atlas.Cylinder.root_even
#print axioms Kasumi.Impact.Atlas.Cylinder.root_outer
#print axioms Kasumi.Impact.Atlas.Cylinder.root_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.root_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.root_strict
#print axioms Kasumi.Impact.Atlas.Cylinder.wide
#print axioms Kasumi.Impact.Atlas.Cylinder.left_band
#print axioms Kasumi.Impact.Atlas.Cylinder.right_band
#print axioms Kasumi.Impact.Atlas.Cylinder.gains
#print axioms Kasumi.Impact.Atlas.Cylinder.full_transfer
#print axioms Kasumi.Impact.Atlas.Cylinder.half_transfer
