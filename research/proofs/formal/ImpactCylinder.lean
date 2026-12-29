import ImpactCylinderMoving
import ImpactCurvedObserve

/-! Surface area, stress and work under a translation. A local nonzero
power can be detected by a nonnegative space-time test in any neighborhood. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled PhaseAffine Surface MeasureTheory Set

variable (S : Sheet) (c : Vec) (σ : ℝ)

theorem advect_area (f : Function3) (φ : Scalar) :
    area (graph (advect S c)) (f ∘ Boost.chart c S.k.succ) (φ ∘ Boost.pull c) =
      area (graph S) f φ := by
  simp only [area,Function.comp_apply,advect_face]
  exact Boost.chart_integral c S.k.succ (fun y => f y * φ (face (graph S) y))

theorem advect_storage (φ : Scalar) :
    area (graph (advect S c)) (energyFlow (isotropic (advect S c) σ) 0) (φ ∘ Boost.pull c) =
      area (graph S) (energyFlow (isotropic S σ) 0) φ := by
  have he : energyFlow (isotropic (advect S c) σ) 0 =
      energyFlow (isotropic S σ) 0 ∘ Boost.chart c S.k.succ := by
    funext y
    simp only [Function.comp_apply,energy_store,isotropic,advect_jacobian]
  rw [he,advect_area]

theorem advect_momentum_work (i : Axis) {φ : Scalar} (hp : Test φ) :
    pairing (advect S c) (momentumFlow (isotropic (advect S c) σ) i) (φ ∘ Boost.pull c) =
      pairing S (momentumFlow (isotropic S σ) i) φ := by
  rw [force_work _ _ (Boost.probe_test c hp),force_work _ _ hp]
  simp only [advect_force]
  exact advect_area S c (fun y => force (isotropic S σ) y i) φ

theorem advect_energy_work {φ : Scalar} (hp : Test φ) :
    pairing (advect S c) (energyFlow (isotropic (advect S c) σ)) (φ ∘ Boost.pull c) =
      pairing S (energyFlow (isotropic S σ)) φ +
        dot (fun i => pairing S (momentumFlow (isotropic S σ) i) φ) c := by
  let E := isotropic S σ
  have he : Surface.power (isotropic (advect S c) σ) =
      (fun y => Surface.power E y + dot (force E y) c) ∘ Boost.chart c S.k.succ :=
    funext fun y => advect_power S c y σ
  rw [power_work _ (Boost.probe_test c hp),he,advect_area,power_work _ hp]
  have h := area_able (graph S) (nice (power_continuous E)) (nice hp.smooth.continuous) hp.cpt
  have hi (i : Axis) (_ : i ∈ Finset.univ) :
      Integrable (fun y => force E y i * φ (face (graph S) y) * c i) volume :=
    (area_able (graph S) (nice (force_continuous E i)) (nice hp.smooth.continuous)
      hp.cpt).mul_const (c i)
  simp only [force_work _ _ hp,area,dot,add_mul,Finset.sum_mul,
    mul_right_comm (force E _ _) (c _)]
  erw [integral_add h (integrable_finset_sum _ hi),integral_finset_sum _ hi]
  simp only [integral_mul_const]
  rfl

theorem power_probe {T : Sheet} (E : Energy T) (y : Vec) (hy : Surface.power E y ≠ 0)
    {A : Set X} (ha : IsOpen A) (hx : face (graph T) y ∈ A) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ φ (face (graph T) y) = 1 ∧ tsupport φ ⊆ A ∧
      0 < Surface.power E y * pairing T (energyFlow E) φ := by
  let g := graph T
  let p := Surface.power E
  let B := A ∩ {x | 0 < p y * p (project g.n x)}
  have hc : Continuous p := power_continuous E
  have hb : IsOpen B := ha.inter (isOpen_lt continuous_const
    (continuous_const.mul (hc.comp (project_smooth g.n).continuous)))
  have hx' : face g y ∈ B :=
    ⟨hx,by change 0 < p y * p (project g.n (face g y))
           rw [face,project_ins]
           exact mul_self_pos.mpr hy⟩
  obtain ⟨φ,hφ,hn,he,hs⟩ := Curved.probe hb hx'
  refine ⟨φ,hφ,hn,he,hs.trans inter_subset_left,?_⟩
  rw [power_work E hφ,area,←integral_const_mul]
  have hi := area_able g (nice hc) (nice hφ.smooth.continuous) hφ.cpt
  refine integral_pos_of_integrable_nonneg_nonzero (x := y)
    (continuous_const.mul (hc.mul (hφ.smooth.continuous.comp (face_cont g))))
    (hi.const_mul (p y)) ?_ ?_
  · intro z
    change 0 ≤ p y * (p z * φ (face g z))
    by_cases hz : φ (face g z) = 0
    · simp [hz]
    have hp : 0 < p y * p (project g.n (face g z)) := (hs (subset_tsupport φ hz)).2
    rw [face,project_ins] at hp
    rw [←mul_assoc]
    exact mul_nonneg hp.le (hn _)
  change p y * (p y * φ (face g y)) ≠ 0
  rw [he,mul_one]
  exact mul_ne_zero hy hy

theorem transverse_detectable (R : ℝ) (hR : 0 < R) (v y : Vec) (γ : ℝ)
    (hγ : γ ≠ 0) (hc : v 2 = 0) (hv : v 1 ≠ 0) (hy : |y 2| < R/2)
    {A : Set X} (ha : IsOpen A) (hx : face (graph (moving R hR v)) y ∈ A) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ φ (face (graph (moving R hR v)) y) = 1 ∧ tsupport φ ⊆ A ∧
      0 < (γ/R * v 1) *
        pairing (moving R hR v) (energyFlow (isotropic (moving R hR v) γ)) φ := by
  rw [←transverse_power R hR v y γ hc hy]
  exact power_probe _ y (transverse_power_ne R hR v y γ hγ hc hv hy) ha hx

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_area
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_storage
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_momentum_work
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_energy_work
#print axioms Kasumi.Impact.Atlas.Cylinder.power_probe
#print axioms Kasumi.Impact.Atlas.Cylinder.transverse_detectable
