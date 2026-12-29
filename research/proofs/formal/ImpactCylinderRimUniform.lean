import ImpactCylinderRimGlobal

/-! Uniform comparison of the ordinary five-by-five sensing matrices.
Only the 25 basis evaluations are needed for the error test. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

def idealOperator (p : ℝ) : Channels →ₗ[ℝ] Channels where
  toFun := idealSignal p
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [idealSignal,rawTotal] <;> ring
  map_smul' := by
    intro t x
    funext i
    fin_cases i <;> simp [idealSignal,rawTotal] <;> ring

def closeRows (A B : Channels →ₗ[ℝ] Channels) (δ : ℝ) :=
  ∀ i j : Fin 5, |A (Pi.single j 1) i - B (Pi.single j 1) i| ≤ δ/5

theorem channel_basis (x : Channels) :
    x = ∑ j : Fin 5, x j • (Pi.single j (1:ℝ) : Channels) := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem uniform_rows {A B : Channels →ₗ[ℝ] Channels} {δ M : ℝ} (h : closeRows A B δ)
    (x : Channels) (hx : ∀ j, |x j| ≤ M) (i : Fin 5) :
    |A x i - B x i| ≤ δ * M := by
  rw [channel_basis x,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g:=fun _ => M*(δ/5)) ?_).trans_eq ?_)
  · intro j _
    rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_sub,abs_mul]
    exact mul_le_mul (hx j) (h i j) (abs_nonneg _) ((abs_nonneg _).trans (hx j))
  simp
  ring

theorem close_eventually (c : Rim.Arc) {p δ : ℝ} (hp : 0 < p) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, closeRows (lensDesign c (cutDesign hp n)) (idealOperator p) δ := by
  unfold closeRows
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h := Metric.tendsto_nhds.mp (ideal_limit c hp (Pi.single j 1) i) (δ/5) (by positivity)
  exact h.mono fun _ he => by rw [Real.dist_eq] at he; exact he.le

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.channel_basis
#print axioms Kasumi.Impact.Atlas.Cylinder.uniform_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.close_eventually
