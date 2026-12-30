import ImpactBoostFlux

/-! Classical balances in the new frame. Material transport of every
entry of F, the column constraints and regularity are carried along.
The divergence formulas also record the effect of a mass residual. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

variable (c : Vec) {b : Body} {x : X}

theorem smooth_row (h : ∀ q k, ContDiff ℝ 1 (Flow.row b q k)) :
    ∀ q k, ContDiff ℝ 1 (Flow.row (body c b) q k) := by
  have hm : ∀ k, ContDiff ℝ 1 (mass b k) := h .mass
  have hp : ∀ i k, ContDiff ℝ 1 (momentum b i k) := fun i => h (.impulse i)
  have he : ∀ k, ContDiff ℝ 1 (total b k) := h .energy
  have hu : ∀ k, ContDiff ℝ 1 (thermal b k) := h .caloric
  have hc (a : Axis) (hb : b.solid = true) : ∀ k, ContDiff ℝ 1 (Piola.column b a k) := by
    simpa only [Flow.row,Flow.solidOnly,hb,if_true] using h (.column a)
  intro q k
  cases q with
  | mass =>
    rw [Flow.row,mass_body]
    exact carry_smooth c hm k
  | impulse i =>
    rw [Flow.row,momentum_body]
    exact carry_smooth c (addScaled_smooth _ (hp i) hm) k
  | energy =>
    rw [Flow.row,total_body]
    exact carry_smooth c
      (addScaled_smooth 1 (addScaled_smooth _ he hm) (weighted_smooth c hp)) k
  | caloric =>
    rw [Flow.row,thermal_body]
    exact carry_smooth c hu k
  | column a =>
    rw [Flow.row,Flow.solidOnly,column_body]
    split
    · exact carry_smooth c (hc a (by assumption)) k
    exact contDiff_const (c := (0 : ℝ))
  | strain i a =>
    rw [Flow.row,Flow.solidOnly,evolution_body]
    split
    · next hb =>
        change b.solid = true at hb
        have hf : ∀ j, ContDiff ℝ 1 (Piola.evolution b i a j) := by
          simpa only [Flow.row,Flow.solidOnly,hb,if_true] using h (.strain i a)
        exact carry_smooth c (addScaled_smooth _ hf (hc a hb)) k
    exact contDiff_const (c := (0 : ℝ))

theorem smooth_all {I : Type} {m : Flow.State I} (h : Flow.smooth_all m) :
    Flow.smooth_all (state c m) := fun i => smooth_row c (b := m.phase i) (h i)

theorem energyMix_diff (h : Regular b x) (k : Slot) :
    DifferentiableAt ℝ (energyMix c b k) x :=
  addScaled_diff 1 (addScaled_diff _ h.e h.m) (weighted_diff c h.p) k

theorem regular (h : Regular b (pull c x)) : Regular (body c b) x := by
  refine ⟨h.potential,fun i => ?_,fun i a => ?_,?_,fun i => ?_,?_,?_⟩
  · exact ((h.velocity i).comp x (pull_diff c x)).add_const (c i)
  · exact (h.deform i a).comp x (pull_diff c x)
  · rw [mass_body]
    exact carry_diff c h.m
  · rw [momentum_body]
    exact carry_diff c (addScaled_diff _ (h.p i) h.m)
  · rw [thermal_body]
    exact carry_diff c h.u
  rw [total_body]
  exact carry_diff c (energyMix_diff c h)

theorem divergence_mass (h : Regular b (pull c x)) :
    divergence (mass (body c b)) x = divergence (mass b) (pull c x) := by
  rw [mass_body,divergence_carry c h.m]

theorem divergence_momentum (h : Regular b (pull c x)) (i : Axis) :
    divergence (momentum (body c b) i) x = divergence (momentum b i) (pull c x) +
      c i * divergence (mass b) (pull c x) := by
  rw [momentum_body,divergence_carry c (addScaled_diff _ (h.p i) h.m),
    divergence_addScaled _ (h.p i) h.m]

theorem divergence_total (h : Regular b (pull c x)) :
    divergence (total (body c b)) x = divergence (total b) (pull c x) +
      dot c c / 2 * divergence (mass b) (pull c x) +
      ∑ i, c i * divergence (momentum b i) (pull c x) := by
  rw [total_body,divergence_carry c (energyMix_diff c h),energyMix,
    divergence_addScaled 1 (addScaled_diff _ h.e h.m) (weighted_diff c h.p),
    divergence_addScaled _ h.e h.m,divergence_weighted c h.p,one_mul]

theorem divergence_thermal (h : Regular b (pull c x)) :
    divergence (thermal (body c b)) x = divergence (thermal b) (pull c x) := by
  rw [thermal_body,divergence_carry c h.u]

theorem divergence_column (b : Body) (x : X) (a : Axis) :
    divergence (Piola.column (body c b) a) x = divergence (Piola.column b a) (pull c x) := by
  rw [Piola.column_divergence,Piola.column_divergence]
  exact sum_congr rfl fun i _ => dx_space c x (fun y => b.ρ y * b.F y i a) i

theorem divergence_evolution (h : Regular b (pull c x)) (i a : Axis) :
    divergence (Piola.evolution (body c b) i a) x =
      divergence (Piola.evolution b i a) (pull c x) -
        c i * divergence (Piola.column b a) (pull c x) := by
  have he := Piola.evolution_diff h i a
  have hc := Piola.column_diff h a
  rw [evolution_body,divergence_carry c (addScaled_diff _ he hc),
    divergence_addScaled _ he hc,neg_mul,sub_eq_add_neg]

theorem solenoidal (h : Flow.Solenoidal b (pull c x)) :
    Flow.Solenoidal (body c b) x := by
  intro hb a
  rw [divergence_column]
  exact h hb a

theorem equations {f : Vec} {s : ℝ} (h : Equations b (pull c x) f s) :
    Equations (body c b) x f (s - dot c f) := by
  refine ⟨regular c h.toRegular,h.density,h.shear,h.volume,?_,fun i => ?_,?_,fun i a => ?_⟩
  · rw [divergence_mass c h.toRegular,h.continuity]
  · rw [divergence_momentum c h.toRegular,h.impulse,h.continuity,mul_zero,add_zero]
  · rw [divergence_total c h.toRegular,h.energy,h.continuity,mul_zero,add_zero]
    simp only [h.impulse,mul_neg,sum_neg_distrib,dot,sub_eq_add_neg]
  rw [advect_body,grad_body]
  exact h.kinematics i a

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.smooth_row
#print axioms Kasumi.Impact.Atlas.Boost.smooth_all
#print axioms Kasumi.Impact.Atlas.Boost.energyMix_diff
#print axioms Kasumi.Impact.Atlas.Boost.regular
#print axioms Kasumi.Impact.Atlas.Boost.divergence_mass
#print axioms Kasumi.Impact.Atlas.Boost.divergence_momentum
#print axioms Kasumi.Impact.Atlas.Boost.divergence_total
#print axioms Kasumi.Impact.Atlas.Boost.divergence_thermal
#print axioms Kasumi.Impact.Atlas.Boost.divergence_column
#print axioms Kasumi.Impact.Atlas.Boost.divergence_evolution
#print axioms Kasumi.Impact.Atlas.Boost.solenoidal
#print axioms Kasumi.Impact.Atlas.Boost.equations
