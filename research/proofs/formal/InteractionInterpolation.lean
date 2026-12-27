import InteractionPrior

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

variable {q b : ℝ}
def interpolated (q b p : ℝ) := (1-b)*p+b*q

theorem interp_between {p q b : ℝ} (h : b ∈ Icc (0:ℝ) 1) (hp : p ≤ q) :
    p ≤ interpolated q b p ∧ interpolated q b p ≤ q ∧
    p ≤ interpolated p b q ∧ interpolated p b q ≤ q := by
  unfold interpolated
  have h₁ := mul_nonneg h.1 (sub_nonneg.mpr hp)
  have h₂ := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hp)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂]

theorem interp_admits (h : b ∈ Icc (0:ℝ) 1) (hp : Admits a p) (hq : Admits a q) :
    Admits a (interpolated q b p) := by
  rcases le_total p q with he|he
  · have h₀ := interp_between h he
    exact ⟨hp.1.trans h₀.1,h₀.2.1.trans hq.2⟩
  have h₀ := interp_between h he
  exact ⟨hq.1.trans h₀.2.2.1,h₀.2.2.2.trans hp.2⟩

variable (T : Buried.Train a) (s : Instant a) (h : b ∈ Icc (0:ℝ) 1) (hq : Admits a q)
def tilt : Buried.Train a where
  points := T.points.map (interpolated q b)
  valid := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact interp_admits h (T.valid p hp) hq

theorem tilt_count : (tilt T h hq).points.length = T.points.length := List.length_map _

theorem tilt_pressure :
    Buried.powers (tilt T h hq).points 1 =
      (1-b)*Buried.powers T.points 1 + T.points.length*(b*q) := by
  rw [←sum_affine T (interpolated q b) (1-b) (b*q) (fun _ => rfl)]
  simp [Buried.powers,Buried.testSum,tilt,List.map_map,Function.comp_def]

theorem tilt_sum :
    together (expected (tilt T h hq) s) =
      (1-b)*together (expected T s)+b*together (homogeneous a T.points.length s q) := by
  rw [train_sum s _ (tilt_count T h hq),train_sum s T rfl,tilt_pressure]
  simp only [together,homogeneous,partner]
  ring

theorem compare_sums (f g : ℝ → ℝ) (he : ∀ p, Admits a p → f p ≤ g p) :
    Buried.testSum T.points f ≤ Buried.testSum T.points g := by
  rw [←flat_sum,←flat_sum]
  exact Finset.sum_le_sum fun k _ => he _ (ok T k)

theorem mapped_sum (f : ℝ → ℝ) : Buried.testSum (tilt T h hq).points f =
    Buried.testSum T.points (f ∘ interpolated q b) := by
  simp only [tilt,Buried.testSum,List.map_map]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.interp_between
#print axioms Kasumi.Interaction.interp_admits
#print axioms Kasumi.Interaction.tilt_count
#print axioms Kasumi.Interaction.tilt_pressure
#print axioms Kasumi.Interaction.tilt_sum
#print axioms Kasumi.Interaction.compare_sums
#print axioms Kasumi.Interaction.mapped_sum
