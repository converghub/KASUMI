import FanIteration
import FullKrylov
import WeightedGraph

/-! The nonlinear backward ALE update at common velocity reduces to a scaled positive graph system. Mean-start weighted CG and unrestarted minimum-residual search terminate in at most two steps for arbitrary temperature data. -/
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

def scalar (t δ : ℝ) := 1+meanScale t δ
def coupling (t δ : ℝ) := δ*span (t+δ)/scalar t δ
def rhs (t δ : ℝ) (U : Temp) := fun i => U i/scalar t δ
def matrix (a : Range) (t δ : ℝ) := op (weight a) Buried.mix (coupling t δ)
def meanStart (a : Range) (t δ : ℝ) (U : Temp) := mean (weight a) (rhs t δ U)
def cgTemp (a : Range) (t δ : ℝ) (U : Temp) (n : ℕ) :=
  ExactCG.solve (pair (weight a)) (matrix a t δ) (rhs t δ U) (meanStart a t δ U) n

include hδ in
theorem scalar_positive (t : ℝ) : 0 < scalar t δ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hδ (thin_pos _).le)

include hδ ht
theorem coupling_nonneg : 0 ≤ coupling t δ :=
  div_nonneg (mul_nonneg hδ (span_pos (add_nonneg ht hδ)).le) (scalar_positive hδ _).le

theorem matrix_injective (a : Range) : Function.Injective (matrix a t δ) :=
  WeightedGraph.injective (weight_pos a) Buried.exchange_law (coupling_nonneg ht hδ)

omit ht in
theorem thermal_residual (U W : Temp) :
    scalar t δ*(matrix a t δ W i-rhs t δ U i)=
      W i-U i-δ*cooling a (t+δ) W i := by
  have hs := scalar_positive hδ t
  rw [matrix,WeightedGraph.apply,rhs,coupling,cooling]
  have hw := weight_pos a i
  field_simp
  unfold scalar meanScale
  ring

omit ht in
theorem thermal_linear :
    thermalStep a t δ U W W ↔ matrix a t δ W=rhs t δ U := by
  rw [funext_iff]
  constructor <;> intro hh i
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ (scalar_positive hδ t).ne'
    rw [thermal_residual _ hδ,mul_zero,hh i,sub_self]
  apply sub_eq_zero.mp
  rw [←thermal_residual _ hδ,hh i,sub_self,mul_zero]

theorem cg_two (a : Range) (U : Temp) :
    matrix a t δ (cgTemp a t δ U 2)=rhs t δ U :=
  WeightedGraph.exact (weight_pos a) Buried.exchange_law (coupling_nonneg ht hδ) (rhs t δ U)

theorem cg_divisors (a : Range) (U : Temp) (n : ℕ) :
    let G := pair (weight a)
    let A := matrix a t δ
    let w := ExactCG.run G A (rhs t δ U) (meanStart a t δ U) n
    w.r ≠ 0 → 0 < G w.p (A w.p) ∧ 0 < G w.r w.r ∧ 0 < ExactCG.alpha G A w :=
  ExactCG.denominators (WeightedGraph.setup (weight_pos a) Buried.exchange_law
    (coupling_nonneg ht hδ))
    (WeightedGraph.start (weight_pos a) _ _ _) n

theorem gmres_two (a : Range) (U : Temp) (f : Temp → ℝ) (hf : f 0=0)
    (hp : ∀ Y, Y ≠ 0 → 0 < f Y) :
    let b := rhs t δ U
    let A := matrix a t δ
    let x := meanStart a t δ U
    (∃ d, Minimizes A b x 2 f d) ∧ (∀ d, Minimizes A b x 2 f d → A (x+d)=b) :=
  FullKrylov.gmres _ _ _ (WeightedGraph.fluct (weight a)) (matrix_injective ht hδ _)
    (WeightedGraph.stable (weight_pos a) Buried.exchange_law _)
    (WeightedGraph.start (weight_pos a) _ _ _) _ (WeightedGraph.bound (weight_pos a)) _ hf hp

end Kasumi.Fan
#print axioms Kasumi.Fan.scalar_positive
#print axioms Kasumi.Fan.coupling_nonneg
#print axioms Kasumi.Fan.matrix_injective
#print axioms Kasumi.Fan.thermal_residual
#print axioms Kasumi.Fan.thermal_linear
#print axioms Kasumi.Fan.cg_two
#print axioms Kasumi.Fan.cg_divisors
#print axioms Kasumi.Fan.gmres_two
