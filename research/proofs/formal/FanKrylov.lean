import FanThermal

/-! The full nonlinear backward system has a unique positive solution from any three positive phase temperatures at common velocity. An observable residual controls any trial temperature, including an early stop. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

open WeightedGraph (pair op mean)
open FullKrylov (space grade Minimizes)
variable {δ c d : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
variable {U W R : Temp} {q : Cell}


include ht hδ
theorem matrix_minimum (x : Temp) (i : I) :
    ∃ k, matrix a t δ x k ≤ x i := by
  obtain ⟨k,_,hk⟩ := univ.exists_min_image x ⟨i,mem_univ _⟩
  have hh : lap Buried.mix x k ≤ 0 := sum_nonpos fun l _ =>
    mul_nonpos_of_nonneg_of_nonpos (Buried.exchange_law.2 k l)
      (sub_nonpos.mpr (hk l (mem_univ _)))
  exact ⟨k,(add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (coupling_nonneg ht hδ) (div_nonpos_of_nonpos_of_nonneg hh (weight_pos a k).le))).trans
    (hk i (mem_univ _))⟩

theorem matrix_maximum {x : Temp} {r : ℝ} (h : ∀ k, |matrix a t δ x k| ≤ r) :
    ∀ i, |x i| ≤ r := by
  intro i
  obtain ⟨k,hk⟩ := matrix_minimum (a:=a) ht hδ x i
  obtain ⟨l,hl⟩ := matrix_minimum (a:=a) ht hδ (-x) i
  rw [map_neg,Pi.neg_apply,Pi.neg_apply,neg_le_neg_iff] at hl
  exact abs_le.mpr ⟨(abs_le.mp (h k)).1.trans hk,hl.trans (abs_le.mp (h l)).2⟩

theorem solution_positive (hp : positive U) (hh : matrix a t δ W=rhs t δ U) :
    positive W := by
  intro i
  obtain ⟨k,hk⟩ := matrix_minimum (a:=a) ht hδ W i
  rw [hh] at hk
  exact (div_pos (hp k) (scalar_positive hδ t)).trans_le hk

theorem finite_update (hp : positive U) (hh : matrix a t δ W=rhs t δ U) :
    Back D B z L hL t δ (row a D B z t U) q ↔ q=row a D B z (t+δ) W := by
  have hW := solution_positive ht hδ hp hh
  have he := (update_iff D B z L hL ht hδ hp hW hW).mpr ((thermal_linear hδ).mpr hh)
  exact ⟨fun hq => backward_unique D B z L hL ht hδ hp hq he,fun hq => hq.symm ▸ he⟩

theorem backward_cg (hp : positive U) :
    Back D B z L hL t δ (row a D B z t U) q ↔ q=row a D B z (t+δ) (cgTemp a t δ U 2) :=
  finite_update D B z L hL ht hδ hp (cg_two ht hδ a U)

theorem backward_gmres (hp : positive U) (f : Temp → ℝ) (hf : f 0=0)
    (hy : ∀ Y, Y ≠ 0 → 0 < f Y) :
    let b := rhs t δ U
    let A := matrix a t δ
    let x := meanStart a t δ U
    (∃ d, Minimizes A b x 2 f d) ∧
    (∀ d, Minimizes A b x 2 f d →
      (Back D B z L hL t δ (row a D B z t U) q ↔ q=row a D B z (t+δ) (x+d))) := by
  obtain ⟨he,hw⟩ := gmres_two ht hδ a U f hf hy
  exact ⟨he,fun d hd => finite_update D B z L hL ht hδ hp (hw d hd)⟩

def heatDefect (a : Range) (t δ : ℝ) (U W : Temp) (i : I) :=
  W i-U i-δ*cooling a (t+δ) W i

theorem residual_bound {ε r : ℝ} {Y Z : Temp}
    (hu : ∀ k, |Y k-U k| ≤ ε) (hr : ∀ k, |heatDefect a t δ Y Z k| ≤ r)
    (hh : matrix a t δ W=rhs t δ U) :
    ∀ i, |Z i-W i| ≤ (ε+r)/scalar t δ := by
  have hs := scalar_positive hδ t
  change ∀ i, |(Z-W) i| ≤ _
  apply matrix_maximum (a:=a) ht hδ
  intro k
  have he : scalar t δ*(matrix a t δ (Z-W) k)=heatDefect a t δ Y Z k+(Y k-U k) := by
    rw [map_sub,Pi.sub_apply,hh,thermal_residual _ hδ,heatDefect]
    ring
  rw [le_div_iff₀ hs,mul_comm,←abs_of_pos hs,←abs_mul,he,add_comm ε]
  exact (abs_add_le _ _).trans (add_le_add (hr k) (hu k))

end Kasumi.Fan
#print axioms Kasumi.Fan.matrix_minimum
#print axioms Kasumi.Fan.matrix_maximum
#print axioms Kasumi.Fan.solution_positive
#print axioms Kasumi.Fan.finite_update
#print axioms Kasumi.Fan.backward_cg
#print axioms Kasumi.Fan.backward_gmres
#print axioms Kasumi.Fan.residual_bound
