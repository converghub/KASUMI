import ImpactDiffuseFrontBody

/-!
Uniform mechanical ellipticity and strict coupled rank-one positivity for all admitted caloric
laws at every orientation-preserving deformation.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open CrystalStability (jacRate affine_jacobian)
open Interface.Germ (rankEnergy)
open Rail.Stability (tagged)

variable (D : Regime) {G : Plane → ℝ} (hg : Envelope.Stable G) (F : Mat) (s : ℝ) (a b : Vec) (c : ℝ)

def elasticRay (F : Mat) (a b : Vec) (t : ℝ) := (elasticLaw D).W (deformed F a b t)
def thermalRay (G : Plane → ℝ) (F : Mat) (s : ℝ) (a b : Vec) (c t : ℝ) :=
  G (line (Envelope.pair (jac F) s) (Envelope.pair (jacRate F a b) c) t)

theorem ray_split :
    rankEnergy (elasticLaw D).W 1 (tagged hg one_pos) F s a b c =
      fun t => elasticRay D F a b t + thermalRay G F s a b c t := by
  funext t
  simp only [rankEnergy,affine_jacobian,one_mul,tagged,Rail.Stability.encode,mul_one,
    thermalRay,elasticRay,deformed]
  congr 2
  ext i
  fin_cases i <;> rfl

include hg in
theorem ray_smooth (hf : 0 < jac F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (thermalRay G F s a b c) 0 := by
  let x := Envelope.pair (jac F) s
  let v := Envelope.pair (jacRate F a b) c
  have h : line x v 0 ∈ positive := by rw [line_zero]; exact hf
  exact (hg _ h).smooth.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))

theorem curvature (hf : 0 < jac F) :
    HasDerivAt (deriv (rankEnergy (elasticLaw D).W 1 (tagged hg one_pos) F s a b c))
      (D.k * (dot a a * dot b b) + deriv (deriv (thermalRay G F s a b c)) 0) 0 := by
  have ht := ray_smooth hg F s a b c hf
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (thermalRay G F s a b c)) 0 :=
    (Observation.smooth_D ht).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  have he : HasDerivAt (deriv (elasticRay D F a b)) (D.k * (dot a a * dot b b)) 0 := by
    rw [← rank_size]
    exact slope_elastic D F a b
  rw [ray_split]
  apply (he.add (hd.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq
  filter_upwards [Observation.adjacent ht] with t h
  exact deriv_add (rate D F a b t).differentiableAt h

include hg in
theorem nonnegative (hf : 0 < jac F) :
    0 ≤ deriv (deriv (thermalRay G F s a b c)) 0 := by
  by_cases h : Envelope.pair (jacRate F a b) c = 0
  · have he : thermalRay G F s a b c = fun _ => G (Envelope.pair (jac F) s) := by
      funext t
      simp [thermalRay,h,line]
    rw [he]
    simp
  exact ((hg (Envelope.pair (jac F) s) hf).positive _ _ _ (line_zero _ _) h).le

theorem coercive (hf : 0 < jac F) :
    D.k * (dot a a * dot b b) ≤
      deriv (deriv (rankEnergy (elasticLaw D).W 1 (tagged hg one_pos) F s a b c)) 0 := by
  rw [(curvature D hg _ _ _ _ _ hf).deriv]
  exact le_add_of_nonneg_right (nonnegative hg _ _ _ _ _ hf)

theorem elliptic (hf : 0 < jac F) (h : (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0) :
    0 < deriv (deriv (rankEnergy (elasticLaw D).W 1 (tagged hg one_pos) F s a b c)) 0 := by
  rcases h with ⟨ha,hb⟩|hc
  · exact lt_of_lt_of_le (mul_pos D.k_pos (mul_pos (rank_positive ha) (rank_positive hb)))
      (coercive D hg _ _ _ _ _ hf)
  rw [(curvature D hg _ _ _ _ _ hf).deriv]
  have hne : Envelope.pair (jacRate F a b) c ≠ 0 := fun he =>
    hc (congrArg (fun v : Plane => v 1) he)
  have hn (v : Vec) : 0 ≤ dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact add_pos_of_nonneg_of_pos (mul_nonneg D.k_pos.le (mul_nonneg (hn a) (hn b)))
    ((hg (Envelope.pair (jac F) s) hf).positive _ _ _ (line_zero _ _) hne)

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.ray_split
#print axioms Kasumi.Impact.Atlas.DiffuseFront.ray_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.curvature
#print axioms Kasumi.Impact.Atlas.DiffuseFront.nonnegative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.coercive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.elliptic
