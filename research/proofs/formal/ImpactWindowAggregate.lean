import ImpactWindowSeries

/-! Signed aggregation retains the common thermal degree of freedom. Cancellation is exact before absolute values are taken. Numerical errors here come from one shared enclosure. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Kasumi.Impact.Envelope Film

variable {r : Rig} {k₀ : ℝ} {S : Material} {ι : Type*} [Fintype ι]
variable (s : ι → Sensor r) (wt : ι → ℝ)

def coefficient := ∑ i, wt i*slope (s i)
def intercept (o : Archive r) := ∑ i, wt i*offset o (s i)
def aggregate (S : Material) (v : Models r) := ∑ i, wt i*response S v (s i)

def midpoint (o : Archive r) := coefficient s wt * (cap r/2) + intercept s wt o

variable (h : MaterialConditions r k₀ S)
include h

theorem aggregate_eq (v : Models r) :
    aggregate s wt S v = coefficient s wt * Stability.heat v + intercept s wt (common r S) := by
  simp only [aggregate,coefficient,intercept,affine_response h,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,mul_assoc]

theorem aggregate_bound (d y ε : ℝ) :
    (∀ v : Models r, |aggregate s wt S v + d - y| ≤ ε) ↔
    |midpoint s wt (common r S) + d - y| + |coefficient s wt| * (cap r/2) ≤ ε := by
  let a := coefficient s wt
  let b := intercept s wt (common r S)
  have hw := affine_spread (cap_pos r).le a (b + d - y) ε
  rw [spread,if_neg (cap_pos r).ne,zero_add,sub_zero] at hw
  simp only [aggregate_eq s wt h,midpoint,sub_eq_add_neg,add_assoc,a,b] at hw ⊢
  rw [←hw]
  constructor
  · intro hf q hq
    obtain ⟨v,rfl⟩ := (exact_choice (positive_solid r) q).mpr hq
    exact hf v
  exact fun hf v => hf _ (heat_mem v)

theorem aggregate_risk (A : Archive r → ℝ) (D α β γ ε : ℝ) {R U : ℝ}
    (hr : 0 ≤ R) (hu : 0 ≤ U) :
    (∀ v : Models r, ∀ x y z, CoupledErrors D R U x y z →
      |aggregate s wt S v + α*x + β*y + γ*z - A (inspect S v)| ≤ ε) ↔
    |midpoint s wt (common r S) + α*D - A (common r S)| +
      (|coefficient s wt| * (cap r/2) + Film.margin R U α β γ) ≤ ε := by
  simp only [identical h,signed_spread D R U α β γ _ (A (common r S)) ε hr hu,
    ←le_sub_iff_add_le]
  rw [aggregate_bound s wt h,le_sub_iff_add_le,le_sub_iff_add_le,add_assoc]

theorem cancellation :
    (∃ A : Archive r → ℝ, ∀ v : Models r, aggregate s wt S v = A (inspect S v)) ↔
      coefficient s wt = 0 := by
  constructor
  · rintro ⟨A,hA⟩
    have he := (aggregate_bound s wt h 0 (A (common r S)) 0).mp
      (fun v => by rw [hA v,identical h v,add_zero,sub_self,abs_zero])
    have hm := le_trans (le_add_of_nonneg_left (abs_nonneg _)) he
    have hx := (mul_nonneg (abs_nonneg _) (half_pos (cap_pos r)).le).antisymm hm
    exact abs_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right (half_pos (cap_pos r)).ne')
  exact fun hc => ⟨intercept s wt,fun v => by
    rw [aggregate_eq s wt h v,identical h v,hc,zero_mul,zero_add]⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.aggregate_eq
#print axioms Kasumi.Impact.Atlas.Rail.Window.aggregate_bound
#print axioms Kasumi.Impact.Atlas.Rail.Window.aggregate_risk
#print axioms Kasumi.Impact.Atlas.Rail.Window.cancellation
