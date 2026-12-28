import Base
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Weighted Neumann correction on a closed mesh. The auxiliary input
flux f and the pressure flux need only have the same divergence. -/
noncomputable section
namespace Kasumi
variable {V E : Type}

/-- Positive outflow is a pressure drop in the stored orientation.
Conductances are independent of the uncertainty radii G.cap. -/
def gradFlux (G : Net V E) (c : E → ℝ) (p : V → ℝ) (e : E) : ℝ :=
  c e * (p (G.src e) - p (G.dst e))

variable [Fintype V] [DecidableEq V] [Fintype E]

private def lap (G : Net V E) (c : E → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun p := div G (gradFlux G c p)
  map_add' p q := by
    funext i
    simp only [div, gradFlux, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  map_smul' a p := by
    funext i
    simp only [div, gradFlux, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring

/-- Discrete integration by parts, including loops and parallel faces. -/
theorem green_identity (G : Net V E) (p : V → ℝ) (f : E → ℝ) :
    ∑ i, p i * div G f i = ∑ e, (p (G.src e) - p (G.dst e)) * f e := by
  simp only [div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Fintype.sum_ite_eq, sub_mul]

private theorem flat_of_energy_zero (G : Net V E) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (p : V → ℝ) (h : ∑ i, p i * div G (gradFlux G c p) i = 0) :
    ∀ e, p (G.src e) - p (G.dst e) = 0 := by
  rw [green_identity] at h
  simp only [gradFlux, mul_left_comm _ (c _) _, ← sq] at h
  intro e
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hc j).le (sq_nonneg (p (G.src j) - p (G.dst j))))).mp h
      e (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hc e).ne')

private theorem dot_representation (φ : Module.Dual ℝ (V → ℝ)) :
    ∃ p : V → ℝ, ∀ r : V → ℝ, φ r = ∑ i, p i * r i := by
  refine ⟨fun i => φ (Pi.single i 1), fun r => ?_⟩
  have h : ∑ i, r i • (Pi.single i 1 : V → ℝ) = r := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hr := congrArg φ h
  rw [map_sum] at hr
  rw [← hr]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Every feasible divergence has a pressure solution, including on
disconnected and empty meshes. No invertibility or gauge is assumed. -/
theorem pressure_exists (G : Net V E) (c : E → ℝ) (hc : ∀ e, 0 < c e) (f : E → ℝ) :
    ∃ p, div G (gradFlux G c p) = div G f := by
  change div G f ∈ LinearMap.range (lap G c)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨p, hp⟩ := dot_representation φ
  have h : φ (div G (gradFlux G c p)) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨p, rfl⟩
  rw [hp] at h
  rw [hp, green_identity]
  simp [flat_of_energy_zero G c hc p h]

/-- Pressure itself need not be unique. Its induced face flux is. -/
theorem pressure_flux_unique (G : Net V E) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {p q : V → ℝ} (h : div G (gradFlux G c p) = div G (gradFlux G c q)) :
    gradFlux G c p = gradFlux G c q := by
  have hz : div G (gradFlux G c (p - q)) = 0 := by
    change lap G c (p - q) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  have hh := flat_of_energy_zero G c hc (p - q) (by simp [hz])
  funext e
  specialize hh e
  simp only [Pi.sub_apply] at hh
  unfold gradFlux
  congr 1
  linarith only [hh]

#print axioms Kasumi.green_identity
#print axioms Kasumi.pressure_exists
#print axioms Kasumi.pressure_flux_unique
end Kasumi
