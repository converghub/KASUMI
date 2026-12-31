import ImpactWindowTrace

/-! Necessary and sufficient estimation guarantees for arbitrary processing of the archive. The minimax decoder uses only the merged ledger, the exposure and the five end data. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable (h : MaterialConditions r k₀ S)
include h

open Control Film

variable {a b : ℝ} {ws : List Wall}
variable (s : Rim.Sample r c ws a b)
include s

theorem shock_range (x : ℝ) :
    (∃ v : Models r, inspect S v = common r S ∧
      (report r f c S ws a b (Stability.heat v)).front = x) ↔
    x ∈ Ioo (Stability.floor r f (Control.unit (slab a b ws)))
      (Stability.floor r f (Control.unit (slab a b ws)) + width r (Control.unit (slab a b ws))) := by
  simp only [identical h,report_eq f c h,true_and]
  change (∃ v : Models r, arcHeats r f c (Control.unit (slab a b ws)) (Stability.heat v) 0 = x) ↔ _
  simp only [arc_eq f c (Rim.sees s),attainable f (Rim.sees s)]

variable (d : ℝ) (w : Fin 5 → ℝ) (D α β γ : ℝ) {R U : ℝ}

def decode (f : Profile) (c : Rim.Arc) (ws : List Wall) (a b : ℝ)
    (d : ℝ) (w : Fin 5 → ℝ) (D α : ℝ) (t : Trace) (o : Archive r) :=
  observe d w (restore f c o ws a b (limit t/2)) + α*D

theorem computed (v : Models r) (i : Bool) (x : X) (hy : x 2 < 2) :
    decode f c ws a b d w D α (readTrace r c S i x) (inspect S v) =
      Stability.estimate r f c ws a b d w D α := by
  rw [decode,limit_eq c r S i x hy,reconstruct f c h v s,report_eq f c h]
  rfl

theorem risk (A : Archive r → ℝ) (e : ℝ) (hr : 0 ≤ R) (hu : 0 ≤ U) :
    (∀ v : Models r, ∀ x y z, CoupledErrors D R U x y z →
      |observe d w (report r f c S ws a b (Stability.heat v)) +
        α*x + β*y + γ*z - A (inspect S v)| ≤ e) ↔
    |Stability.estimate r f c ws a b d w D α - A (common r S)| +
      price d w (width r (Control.unit (slab a b ws))) R U α β γ ≤ e := by
  simp only [identical h,report_eq f c h]
  exact arc_risk f c s d w D α β γ _ e hr hu

theorem unique (A : Archive r → ℝ) (hr : 0 ≤ R) (hu : 0 ≤ U) :
    (∀ v : Models r, ∀ x y z, CoupledErrors D R U x y z →
      |observe d w (report r f c S ws a b (Stability.heat v)) +
        α*x + β*y + γ*z - A (inspect S v)| ≤
          price d w (width r (Control.unit (slab a b ws))) R U α β γ) ↔
      A (common r S) = Stability.estimate r f c ws a b d w D α := by
  rw [risk f c h s d w D α β γ A _ hr hu]
  simp [sub_eq_zero]
  exact eq_comm

theorem identifiable (hr : 0 < R) (hu : 0 < U) :
    (∃ A : Archive r → ℝ, ∀ v : Models r, ∀ x y z, CoupledErrors D R U x y z →
      observe d w (report r f c S ws a b (Stability.heat v)) +
        α*x + β*y + γ*z = A (inspect S v)) ↔ w 0 = d ∧ α = β ∧ β = γ := by
  simp only [identical h,report_eq f c h]
  rw [←exact_when f c s d w D α β γ hr hu]
  exact ⟨fun ⟨A,hA⟩ => ⟨A (common r S),hA⟩,fun ⟨a,ha⟩ => ⟨fun _ => a,ha⟩⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.shock_range
#print axioms Kasumi.Impact.Atlas.Rail.Window.computed
#print axioms Kasumi.Impact.Atlas.Rail.Window.risk
#print axioms Kasumi.Impact.Atlas.Rail.Window.unique
#print axioms Kasumi.Impact.Atlas.Rail.Window.identifiable
