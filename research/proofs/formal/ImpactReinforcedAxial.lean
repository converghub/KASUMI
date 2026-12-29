import ImpactReinforcedChart
import ImpactReinforcedTwinState

/-! The compatible axial modes have zero stored-energy curvature.
Thus changing the reinforcement cannot repair a degenerate thermal
Hessian. A uniform lower bound on the full thermoelastic variation
implies a quantitative lower bound on its scaled caloric Hessian. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig tilt stretchJ angle)
open Interface.Germ (rankEnergy)

def axial (v : ℝ) : Vec := ![v,0,0]

theorem axial_norm (v : ℝ) : dot (axial v) (axial v) = v^2 := by
  simp [dot,axial,Fin.sum_univ_three,sq]

theorem axial_motion (J G v t : ℝ) :
    CrystalStability.variation (tilt J G) (axial v) (axial 1) t = tilt (J+t*v) G := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [CrystalStability.variation,tilt,CrystalStability.outer,axial]

def AxialFlat (S : Material) (J G : ℝ) :=
  (fun j => S.W (tilt j G)) =ᶠ[𝓝 J] fun _ => S.W (tilt J G)

theorem axial_second {S : Material} {u : Interface.Caloric} {κ J G s : ℝ}
    (ha : AxialFlat S J G) (hu : ContDiffAt ℝ 2 (chart u) (κ*J,s)) (v c : ℝ) :
    deriv (deriv (rankEnergy S.W κ u (tilt J G) s (axial v) (axial 1) c)) 0 =
      quadratic (scaled u κ J s) v c := by
  let p := (κ*J,s)
  let z := (κ*v,c)
  have ht : Tendsto (fun t => J+t*v) (𝓝 (0:ℝ)) (𝓝 J) := by
    simpa only [zero_mul,add_zero] using
      (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add J).continuousAt.tendsto
  have he : rankEnergy S.W κ u (tilt J G) s (axial v) (axial 1) c =ᶠ[𝓝 0]
      fun t => S.W (tilt J G) + (chart u ∘ ray p z) t := by
    filter_upwards [ha.comp_tendsto ht] with t h
    change S.W (tilt (J+t*v) G) = S.W (tilt J G) at h
    rw [rankEnergy,axial_motion,h,Rail.tilt_jac,mul_add,mul_left_comm κ t]
    rfl
  have hd : deriv (fun t => S.W (tilt J G) + (chart u ∘ ray p z) t) =
      deriv (chart u ∘ ray p z) := by
    funext t
    exact deriv_const_add _
  rw [he.deriv.deriv_eq,hd,(chart_second hu z).2.deriv]
  exact quadratic_chart _ _ _ _ _

theorem necessary_floor {H : Curvature} {m : ℝ} (hm : 0 < m)
    (h : ∀ v c, m * (v^2+c^2) ≤ quadratic H v c) :
    0 < trace H ∧ m/2 ≤ floorValue H := by
  have ha := h 1 0
  have hc := h 0 1
  norm_num [quadratic] at ha hc
  have ht : 0 < trace H := add_pos (hm.trans_le ha) (hm.trans_le hc)
  refine ⟨ht,?_⟩
  rw [floorValue,le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ ht
  have h₁ := h H.c (-H.b)
  have h₂ := h (-H.b) H.a
  unfold quadratic at h₁ h₂
  unfold trace determinant
  linarith only [h₁,h₂,mul_nonneg hm.le (sq_nonneg (H.a-H.c)),mul_nonneg hm.le (sq_nonneg H.b)]

theorem chart_necessary {r : Rig} {S : Material} {x : X} {j i : Bool}
    {u : Interface.Caloric} {s m : ℝ} (hm : 0 < m)
    (ha : AxialFlat S (stretchJ r j) (angle r.d x))
    (hu : ContDiffAt ℝ 2 (chart u) (r.o.ρ⁻¹*stretchJ r j,s))
    (he : Elliptic (twinBody r S j i) x r.o.ρ u s m) :
    SupportsChart u r.o.ρ⁻¹ (stretchJ r j) s (m/2) := by
  refine ⟨hu,necessary_floor hm (fun v c => ?_)⟩
  have hv := he (axial v) (axial 1) c
  rw [axial_norm,axial_norm,one_pow,mul_one] at hv
  exact hv.trans_eq (axial_second ha hu v c)


theorem twin_flat {r : Rig} {S : Material} {w : ℝ} (h : Twin r w S) (J G : ℝ) :
    AxialFlat S J G := by
  have he (j : ℝ) : S.W (tilt j G) = r.d.k/2 * G^2 := by
    have eq : S.W (tilt j G) = (baseline r).W (tilt j G) :=
      congrArg Prod.fst (h.first _ (discrepancy_zero _ _ _))
    simp [eq,baseline,material,Rail.Armour.energy_tilt,Rail.store,Rail.tilt_gram]
  exact Eventually.of_forall fun j => (he j).trans (he J).symm

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_norm
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_motion
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_second
#print axioms Kasumi.Impact.Atlas.Reinforced.necessary_floor
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_necessary
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_flat
