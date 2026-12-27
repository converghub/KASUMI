import InteractionEulerian

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


open MeasureTheory

theorem open_plateau {l u c : ℝ} (h : l ≤ u) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo l u, f x = c) : IntegralAt f l u ((u-l)*c) := by
  have he : (fun _ : ℝ => c) =ᵐ[volume.restrict (uIoc l u)] f := by
    rw [uIoc_of_le h,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => (hf x hx).symm
  have hh := (continuous_const (y:=c)).intervalIntegrable (μ:=volume) l u
  refine ⟨hh.congr he,?_⟩
  rw [←intervalIntegral.integral_congr_ae_restrict he,intervalIntegral.integral_const,smul_eq_mul]

theorem concatenate (ξ D t : ℝ) (n : ℕ) (f : ℝ → ℝ) (C : Fin n → ℝ)
    (hc : ∀ k, IntegralAt f (boundary ξ D t k.val) (boundary ξ D t (k.val+1)) (C k)) :
    IntegralAt f (ξ+D*t) (boundary ξ D t n) (∑ k, C k) := by
  induction n with
  | zero =>
    rw [first_boundary]
    exact ⟨IntervalIntegrable.refl,by simp⟩
  | succ n ih =>
    rw [Fin.sum_univ_castSucc C]
    exact adjacent (ih (fun k => C k.castSucc) (fun k => hc k.castSucc)) (hc (Fin.last n))

end Kasumi.Interaction
#print axioms Kasumi.Interaction.open_plateau
#print axioms Kasumi.Interaction.concatenate
