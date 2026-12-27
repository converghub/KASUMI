import InteractionStrong
import InteractionTraces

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


def pulse (D c r : ℝ) (L : I → ℝ) (i : I) (m : Kind)
    (φ : Test) (t₀ t₁ : ℝ) (a : Range) (p : ℝ) :=
  ∫ t in t₀..t₁, atom L i p t m*φ.val t (lab D c r t (core a p t))

variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (m : Kind) (h : Admits a p) (c r : ℝ) (φ : Test)
  {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

theorem region (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
    (l u : Wall) (hw : RegularLayer a w) :
    strip D c r φ t₀ t₁ l u (current D B z L hL i m w) =
      surface D c r φ t₀ t₁ u (current D B z L hL i m w) -
      surface D c r φ t₀ t₁ l (current D B z L hL i m w) :=
  weak_strip _ _ _ _ hr ht hj l u (layer_solves D B z L hL i m hw)

include hr

theorem shock_difference (t : ℝ) (ht : t ∈ times a) :
    normalRate r (shock a p) (current D B z L hL i m (fore h α r)) t -
    normalRate r (shock a p) (current D B z L hL i m (rear h α r)) t =
    atom L i p t m := by
  have hx : 0 ≤ r*(r*core a p t) := by
    rw [←mul_assoc,←sq,hr,one_mul]
    exact (Buried.partition h ht).1.le
  simp only [normalRate,BuriedWeak.shock,current,shock_rate,fore_same h D B z α r ht,
    rear_same h D B z α r hx ht]
  rw [neg_sub_neg]
  exact jump_at h D B z α r hr L hL i m

theorem contact_difference {U W : Fan.Field} (e : Wall) (he : e.speed = -1)
    (hh : Material (g L hL) (D-r) (value D B z U t (r*e.pos t))
      (value D B z W t (r*e.pos t)))
    (hp : (value D B z U t (r*e.pos t) i).p=(value D B z W t (r*e.pos t) i).p) :
    normalRate r e (current D B z L hL i m U) t =
      normalRate r e (current D B z L hL i m W) t := by
  simp only [normalRate,current,he,contact_rate D r _ _ m hr]
  exact congrArg (r * ·) (contact_transfer m (n:=ray (D-r)) (hh.front i).1 hp)

include ht hj

theorem first_contact :
    surface D c r φ t₀ t₁ (contact a p) (current D B z L hL i m (fore h α r)) =
      surface D c r φ t₀ t₁ (contact a p) (current D B z L hL i m (mid a p α r)) := by
  apply surface_congr _ _ _ _ _ ht
  intro t hu
  refine contact_difference D B z L hL i m r hr _ rfl ?_ ?_
  · rw [fore_same h D B z α r (hj hu),mid_same D B z α r (hj hu)]
    exact inner_contact h D B z α r L hL t
  rfl

theorem second_contact :
    surface D c r φ t₀ t₁ movingEdge (current D B z L hL i m (mid a p α r)) =
      surface D c r φ t₀ t₁ movingEdge (current D B z L hL i m (outerLayer r)) := by
  apply surface_congr _ _ _ _ _ ht
  intro t hu
  refine contact_difference D B z L hL i m r hr _ rfl ?_ ?_
  · rw [mid_same D B z α r (hj hu)]
    exact outer_contact (hj hu) D B z α r L hL p
  rfl

theorem jump_surface :
    surface D c r φ t₀ t₁ (shock a p) (current D B z L hL i m (fore h α r)) -
    surface D c r φ t₀ t₁ (shock a p) (current D B z L hL i m (rear h α r)) =
    pulse D c r L i m φ t₀ t₁ a p := by
  rw [surface,surface,←intervalIntegral.integral_sub
    (surface_integrable D c r φ _ ht hj (layer_solves D B z L hL i m (regular_fore h α r hr)))
    (surface_integrable D c r φ _ ht hj (layer_solves D B z L hL i m (regular_rear h α r hr)))]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t hu
  dsimp only
  rw [←sub_mul,shock_difference D B z α L hL i m h r hr t (hj hu)]
  rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.region
#print axioms Kasumi.Interaction.shock_difference
#print axioms Kasumi.Interaction.contact_difference
#print axioms Kasumi.Interaction.first_contact
#print axioms Kasumi.Interaction.second_contact
#print axioms Kasumi.Interaction.jump_surface
