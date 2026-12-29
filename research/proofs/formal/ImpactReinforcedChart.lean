import ImpactReinforcedHessian
import ImpactReinforcedElliptic

/-! Scale the volume coordinate before taking the eigenvalue bound.
Any C² caloric chart with the stated lower curvature works. The elastic
weight depends only on the common floor, stretch and shear bounds. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig Drive minStretch tilt phase stretchJ)
open Rail.Armour (form energy maxAngle certifiedWeight certifiedMargin)
open CrystalStability (jacRate affine_jacobian)
open Interface.Germ (rankEnergy)

def scaled (u : Interface.Caloric) (κ J s : ℝ) := coefficients u (κ*J,s) κ

theorem rank_curvature {u : Interface.Caloric} {κ J s : ℝ}
    (hu : ContDiffAt ℝ 2 (chart u) (κ*J,s)) (w k G : ℝ) (a b : Vec) (c : ℝ) :
    HasDerivAt (deriv (rankEnergy (energy w k) κ u (tilt J G) s a b c))
      (form w k 0 J G a b + quadratic (scaled u κ J s) (jacRate (tilt J G) a b) c) 0 := by
  let L := jacRate (tilt J G) a b
  let p := (κ*J,s)
  let z := (κ*L,c)
  have he : rankEnergy (energy w k) κ u (tilt J G) s a b c = fun t =>
      energy w k (CrystalStability.variation (tilt J G) a b t) + (chart u ∘ ray p z) t := by
    funext t
    rw [rankEnergy,affine_jacobian,Rail.tilt_jac,mul_add,mul_left_comm κ t]
    rfl
  obtain ⟨hd,hs⟩ := chart_second hu z
  have eq : hessian u p z z = quadratic (scaled u κ J s) L c := quadratic_chart _ _ _ _ _
  rw [he,←eq]
  apply ((Rail.Armour.energy_second w k J G a b).add hs).congr_of_eventuallyEq
  filter_upwards [hd] with t ht
  exact deriv_add (Rail.line_deriv (Rail.Armour.potential w k) (tilt J G) a b t).differentiableAt ht

def SupportsChart (u : Interface.Caloric) (κ J s K : ℝ) : Prop :=
  ContDiffAt ℝ 2 (chart u) (κ*J,s) ∧ 0 < trace (scaled u κ J s) ∧ K ≤ floorValue (scaled u κ J s)

theorem coercive_chart {w m k K J G : ℝ}
    {u : Interface.Caloric} {κ s : ℝ} (hu : SupportsChart u κ J s K)
    (he : Rail.Armour.Coercive w m k K J G) (a b : Vec) (c : ℝ) :
    min K m * (dot a a * dot b b + c^2) ≤
      deriv (deriv (rankEnergy (energy w k) κ u (tilt J G) s a b c)) 0 := by
  rw [(rank_curvature hu.1 w k G a b c).deriv]
  let L := jacRate (tilt J G) a b
  have hn (a : Vec) : 0 ≤ dot a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hm := (mul_le_mul_of_nonneg_right (min_le_right K m) (mul_nonneg (hn a) (hn b))).trans
    (he a b)
  have hs := mul_le_mul_of_nonneg_right (min_le_left K m) (sq_nonneg c)
  have hq := (mul_le_mul_of_nonneg_right hu.2.2 (add_nonneg (sq_nonneg L) (sq_nonneg c))).trans
    (floor_bound hu.2.1 L c)
  have hf : form w k K J G a b = form w k 0 J G a b + K*L^2 := by
    unfold form Rail.Armour.bare L
    ring
  rw [hf] at hm
  change _ ≤ _ + quadratic _ L c
  linarith only [hm,hs,hq]

def chartWeight (r : Rig) (K : ℝ) :=
  certifiedWeight r.d.k K (minStretch (r.material true)) (maxAngle r.d)

def chartMargin (r : Rig) (K : ℝ) :=
  min K (certifiedMargin r.d.k K (minStretch (r.material true)) 1 (maxAngle r.d))

theorem chart_support (r : Rig) {K : ℝ} (hK : 0 < K) :
    0 < chartWeight r K ∧ 0 < chartMargin r K ∧
    ∀ w ≥ chartWeight r K, ∀ j i, ∀ x ∈ Rail.domain r.d, 0 ≤ x 2 →
      ∀ u s, SupportsChart u r.o.ρ⁻¹ (stretchJ r j) s K →
        Elliptic ((layers r w j).phase i) x r.o.ρ u s (chartMargin r K) := by
  obtain ⟨hp,hm,hc⟩ := Rail.Armour.explicit_uniform r.d.stiffness hK
    (Rail.stretch_range (r.material true)).1 1 (maxAngle r.d)
  refine ⟨hp,lt_min hK hm,fun w hw j i x hx hy u s hu a b c => ?_⟩
  exact coercive_chart hu
    (hc w hw _ (phase_stretch r j) _ (Rail.Armour.angle_bound r.d hx hy) K le_rfl) a b c

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.rank_curvature
#print axioms Kasumi.Impact.Atlas.Reinforced.coercive_chart
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_support
