import ImpactReinforcedCaloric

/-! On every tested deformation the prescribed change of thermal
curvature is exactly the square of the volume rate times the chosen
coefficient. Nonnegative increments keep the original lower bound. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (tilt Rig angle stretchJ)
open Rail.Armour (energy)
open CrystalStability (affine_jacobian jacRate)
open Interface.Germ (rankEnergy)
open Interface (Caloric)

variable {f : ℝ → ℝ} {u : Caloric} {κ J z s : ℝ}


def SecondAt (f : ℝ → ℝ) (τ z : ℝ) :=
  ContDiffAt ℝ 2 f τ ∧ HasDerivAt (deriv f) z τ

theorem smooth_second {τ : ℝ} (h : ContDiffAt ℝ 2 f τ) :
    SecondAt f τ (deriv (deriv f) τ) := by
  have hd : ContDiffAt ℝ 1 (deriv f) τ :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact ⟨h,(hd.differentiableAt le_rfl).hasDerivAt⟩

theorem centered_second {τ : ℝ} (hf : AtVolume f τ z) : SecondAt f τ z := by
  refine ⟨((contDiffAt_const.mul (centered_smooth τ).contDiffAt).congr_of_eventuallyEq hf).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)),?_⟩
  have hd : HasDerivAt (fun t => z*(t-τ)) z τ := by
    simpa only [mul_one] using ((hasDerivAt_id' τ).sub_const τ).const_mul z
  apply hd.congr_of_eventuallyEq
  exact hf.deriv.trans (Eventually.of_forall fun t => ((centered_deriv τ t).const_mul z).deriv)

theorem corrected_ray (hf : SecondAt f (κ*J) z)
    (hu : ContDiffAt ℝ 2 (chart u) (κ*J,s)) (v c : ℝ) :
    HasDerivAt (deriv (chart (correctedChart u f) ∘ ray (κ*J,s) (κ*v,c)))
      (quadratic (scaled u κ J s) v c + z * (κ*v)^2) 0 := by
  let p := (κ*J,s)
  let y := (κ*v,c)
  have ht : Tendsto (fun t => κ*J+t*(κ*v)) (𝓝 (0:ℝ)) (𝓝 (κ*J)) := by
    simpa only [zero_mul,add_zero] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (κ*v)).const_add (κ*J)).continuousAt.tendsto
  obtain ⟨hd,hs⟩ := chart_second hu y
  have eq : hessian u p y y = quadratic (scaled u κ J s) v c := quadratic_chart _ _ _ _ _
  rw [←eq]
  have hl (t : ℝ) := ((hasDerivAt_id' t).mul_const (κ*v)).const_add (κ*J)
  have hz : HasDerivAt (fun t => deriv f (κ*J+t*(κ*v)) * (κ*v)) (z*(κ*v)^2) 0 := by
    apply ((hf.2.comp_of_eq 0 (hl 0) (by simp)).mul_const (κ*v)).congr_deriv
    ring
  apply (hs.add hz).congr_of_eventuallyEq
  filter_upwards [hd,ht.eventually (hf.1.eventually (by simp))] with t h₁ h₂
  simpa only [one_mul] using (h₁.hasDerivAt.add ((h₂.differentiableAt (by norm_num)).hasDerivAt.comp t (hl t))).deriv

theorem corrected_curvature (hf : SecondAt f (κ*J) z)
    (hu : ContDiffAt ℝ 2 (chart u) (κ*J,s)) (w k G : ℝ) (a b : Vec) (c : ℝ) :
    let F := tilt J G
    deriv (deriv (rankEnergy (energy w k) κ (correctedChart u f) F s a b c)) 0 =
      deriv (deriv (rankEnergy (energy w k) κ u F s a b c)) 0 + z*(κ*jacRate F a b)^2 := by
  intro F
  let L := jacRate F a b
  let p := (κ*J,s)
  let y := (κ*L,c)
  have he : rankEnergy (energy w k) κ (correctedChart u f) F s a b c = fun t =>
      energy w k (CrystalStability.variation F a b t) +
        (chart (correctedChart u f) ∘ ray p y) t := by
    funext t
    unfold F
    rw [rankEnergy,affine_jacobian,Rail.tilt_jac,mul_add,mul_left_comm κ t]
    rfl
  unfold F at *
  rw [he,(rank_curvature hu w k G a b c).deriv,add_assoc]
  apply HasDerivAt.deriv
  apply ((Rail.Armour.energy_second w k J G a b).add
    (corrected_ray hf hu L c)).congr_of_eventuallyEq
  have hc : ContDiffAt ℝ 2 (chart (correctedChart u f)) p :=
    hu.add (hf.1.comp p contDiffAt_fst)
  filter_upwards [(chart_second hc y).1] with t ht
  exact deriv_add (Rail.line_deriv (Rail.Armour.potential w k) (tilt J G) a b t).differentiableAt ht


variable {r : Rig} {w m : ℝ} {S : Material}

def recordedVolume (t : Trace r) := t.q.o.ρ⁻¹ * stretchJ t.q t.j

def volumeRate (t : Trace r) (a b : Vec) :=
  t.q.o.ρ⁻¹ * jacRate (tilt (stretchJ t.q t.j) (angle t.q.d t.x)) a b

theorem corrected_trace (h : Twin r w S) (t : Trace r) (hf : SecondAt f (recordedVolume t) z)
    (a b : Vec) (c : ℝ) :
    let B := twinBody t.q S t.j t.i
    secondVariation B t.x t.q.o.ρ (correctedChart t.u f) t.s a b c =
      secondVariation B t.x t.q.o.ρ t.u t.s a b c + z * (volumeRate t a b)^2 := by
  simp only [twin_response (same_family h t.family) t.inside t.upper]
  exact corrected_curvature hf t.smooth w t.q.d.k (angle t.q.d t.x) a b c

theorem corrected_elliptic (h : Twin r w S) (t : Trace r) (hf : SecondAt f (recordedVolume t) z)
    (hz : 0 ≤ z) (he : Elliptic (twinBody t.q S t.j t.i) t.x t.q.o.ρ t.u t.s m) :
    Elliptic (twinBody t.q S t.j t.i) t.x t.q.o.ρ (correctedChart t.u f) t.s m := by
  intro a b c
  have hv := corrected_trace h t hf a b c
  dsimp only at hv
  rw [hv]
  exact (he a b c).trans (le_add_of_nonneg_right (mul_nonneg hz (sq_nonneg _)))

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.smooth_second
#print axioms Kasumi.Impact.Atlas.Reinforced.centered_second
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_ray
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_curvature
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_trace
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_elliptic
