import ImpactBoundaryReading

/-! Three normalized normal fluxes in the undisturbed liquid determine
the squared entry drift, the viscous rate and the slip rate. The
sampling point is halfway across the axial liquid interval. The seam
sample is the one-sided current directed into the chosen strip. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film Set

structure Samples where
  first : ℝ
  second : ℝ
  seam : ℝ

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def site (S : Stack) (t : ℝ) : X := ![t,S.depth/2,0,1/2]

def sample (t r : ℝ) := normalFlux d w b i r (site S t) / S.liquid.ρ

theorem site_field {t : ℝ} (ht : t ≤ 0) :
    Solution.field d w b i (site S t) = wet d S.liquid 0 b i := by
  have ha : site S t 0 ≤ S.arrive := ht.trans S.time_pos.le
  have hz : site S t 0 ≤ 0 := ht
  have hl : ¬ site S t 1 ≤ 0 := not_le.mpr (half_pos S.deep)
  have hr : site S t 1 ≤ S.depth := (half_lt_self S.deep).le
  simp only [Solution.field,ite_apply,Release.field,Film.field,if_pos ha,if_pos hz,
    waiting,sheet,initialGas,Row.atPoint,Row.east,still_pos,if_neg hl,if_pos hr,ite_self]

theorem sample_value {t : ℝ} (ht : t ∈ Icc w.start 0) (r : ℝ) :
    sample d w b i t r = r * (drift d t ^ 2 + fluidRate d) + jointRate d := by
  have ha : site S t 0 ≤ S.arrive := ht.2.trans S.time_pos.le
  have hz : site S t 0 ≤ 0 := ht.2
  have hl : ¬ site S t 1 ≤ 0 := not_le.mpr (half_pos S.deep)
  have hr : site S t 1 ≤ S.depth := (half_lt_self S.deep).le
  have hp : site S t ∈ w.box := by
    refine ⟨⟨ht.1,ha.trans w.late.le⟩,?_,⟨le_rfl,zero_le_one⟩,?_⟩
    · rw [still_pos,still_pos]
      exact ⟨w.left_neg.le.trans (le_of_not_ge hl),hr.trans w.right_gt.le⟩
    change (1:ℝ)/2 ∈ Icc (0:ℝ) 1
    exact ⟨by norm_num,by norm_num⟩
  have hm : S.material (site S t) = .liquid := by
    rw [Stack.material,if_pos ha,if_pos hz,if_neg hl,if_pos hr]
  rw [sample,normal_law d w b i r _ hp,Solution.shearingMass,site_field d w b i ht.2,
    show (wet d S.liquid 0 b i).μ (site S t) = d.ν * S.liquid.ρ from rfl,
    if_neg (mul_pos d.viscosity S.liquid.density).ne',Solution.materialMass,hm,if_pos rfl,
    site_field d w b i ht.2]
  change (r * (S.liquid.ρ * 1 * drift d t^2 + S.liquid.ρ * 1 * fluidRate d) +
    S.liquid.ρ * 1 * jointRate d) / S.liquid.ρ = _
  rw [div_eq_iff S.liquid.density.ne']
  ring

def samples : Samples :=
  ⟨sample d w b i w.start 1,sample d w b i 0 1,sample d w b i w.start 0⟩

def contrast := 1 - Real.exp (2 * w.start)
def inferredSquare (P : Samples) := (P.first - P.second) / contrast w
def inferredRate (P : Samples) := P.first - inferredSquare w P - P.seam

theorem contrast_pos : 0 < contrast w := by
  rw [contrast,sub_pos,Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (by norm_num) w.early

theorem samples_eq :
    samples d w b i =
      ⟨drift d w.start ^ 2 + fluidRate d + jointRate d,
       drift d w.start ^ 2 * Real.exp (2 * w.start) + fluidRate d + jointRate d,
       jointRate d⟩ := by
  have hs : w.start ∈ Icc w.start 0 := ⟨le_rfl,w.early.le⟩
  have he : (0:ℝ) ∈ Icc w.start 0 := ⟨w.early.le,le_rfl⟩
  have hd : drift d 0 ^ 2 = drift d w.start ^ 2 * Real.exp (2 * w.start) := by
    rw [←Relax.restart d w.start 0,Relax.decay,sub_zero,mul_pow,sq (Real.exp _),
      ←Real.exp_add,two_mul]
  simp only [samples,sample_value d w b i hs,sample_value d w b i he,hd,
    zero_mul,zero_add,one_mul]

theorem infer_square :
    inferredSquare w (samples d w b i) = drift d w.start ^ 2 := by
  rw [inferredSquare,div_eq_iff (contrast_pos w).ne',samples_eq,contrast]
  dsimp only
  ring

theorem infer_rates :
    let P := samples d w b i
    Real.sqrt (inferredSquare w P) = drift d w.start ∧
    inferredRate w P = fluidRate d ∧ P.seam = jointRate d := by
  dsimp only
  rw [inferredRate,infer_square,Real.sqrt_sq (drift_pos d _).le,samples_eq]
  exact ⟨rfl,by dsimp only; ring,rfl⟩

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.site_field
#print axioms Kasumi.Impact.Boundary.sample_value
#print axioms Kasumi.Impact.Boundary.contrast_pos
#print axioms Kasumi.Impact.Boundary.samples_eq
#print axioms Kasumi.Impact.Boundary.infer_square
#print axioms Kasumi.Impact.Boundary.infer_rates
