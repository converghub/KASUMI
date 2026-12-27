import BuriedWeakWalls

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable (D : ℝ) (b : ℝ → ℝ) (z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (m : Kind) (h : Admits a p) (c r : ℝ) (φ : Test)
  {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

theorem surface_integrable {J : Set ℝ} {Q : Flow} (w : Wall) (ht : t₀ ≤ t₁)
    (hJ : Icc t₀ t₁ ⊆ J) (hQ : Solves J Q) :
    IntervalIntegrable (fun t => normalRate r w Q t*φ.val t (lab D c r t (w.pos t)))
      MeasureTheory.volume t₀ t₁ := by
  obtain ⟨U,F,hU,hF,_⟩ := hQ
  have hp := box (l:=0) (r:=1) (transported w w (weighed D c r φ U) (current D c r φ F)).cv hJ
  have hw := Rectangle.timeSlice ht hp (left_mem_Icc.mpr zero_le_one)
  simp only [transported_left,normal_form D c r φ U F hU hF] at hw
  exact hw

def pulse (D c r : ℝ) (L : I → ℝ) (i : I) (m : Kind)
    (φ : Test) (t₀ t₁ : ℝ) (a : Range) (p : ℝ) :=
  ∫ t in t₀..t₁, atom L i p m*φ.val t (lab D c r t (core a p t))

include hr

theorem shock_difference (t : ℝ) :
    normalRate r (shock a p) (flow D b z L hL i m (inlet h α r)) t -
    normalRate r (shock a p) (flow D b z L hL i m (middle h α)) t =
    atom L i p m := by
  simp only [normalRate,shock,flow,shock_rate]
  rw [neg_sub_neg]
  exact jump_at h D b z α r hr L hL i m

theorem contact_difference {U W : Buried.Field} (e : Wall) (he : e.speed = -1)
    (hh : Material (g L hL) (D-r) (value D b z U t (r*e.pos t))
      (value D b z W t (r*e.pos t)))
    (hp : (value D b z U t (r*e.pos t) i).p=(value D b z W t (r*e.pos t) i).p) :
    normalRate r e (flow D b z L hL i m U) t =
      normalRate r e (flow D b z L hL i m W) t := by
  simp only [normalRate,flow,he,contact_rate D r _ _ m hr]
  exact congrArg (r * ·) (contact_transfer m (n:=ray (D-r)) (hh.front i).1 hp)

include ht

theorem first_contact :
    surface D c r φ t₀ t₁ (contact a p) (flow D b z L hL i m (inlet h α r)) =
      surface D c r φ t₀ t₁ (contact a p) (flow D b z L hL i m (buffer a α r)) :=
  surface_congr _ _ _ _ _ ht fun t _ =>
    contact_difference _ _ _ _ _ _ _ _ hr _ rfl (inner_contact h D b z α r L hL t) rfl

include hj

theorem second_contact :
    surface D c r φ t₀ t₁ movingEdge (flow D b z L hL i m (buffer a α r)) =
      surface D c r φ t₀ t₁ movingEdge (flow D b z L hL i m (ambient r)) :=
  surface_congr _ _ _ _ _ ht fun _ hu =>
    contact_difference _ _ _ _ _ _ _ _ hr _ rfl (outer_contact (hj hu) D b z α r L hL) rfl

theorem jump_surface :
    surface D c r φ t₀ t₁ (shock a p) (flow D b z L hL i m (inlet h α r)) -
    surface D c r φ t₀ t₁ (shock a p) (flow D b z L hL i m (middle h α)) =
    pulse D c r L i m φ t₀ t₁ a p := by
  rw [surface,surface,←intervalIntegral.integral_sub
    (surface_integrable D c r φ _ ht hj (coupled D b z L hL i m (inlet_ready h α r)))
    (surface_integrable D c r φ _ ht hj (coupled D b z L hL i m (middle_ready h α)))]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [←sub_mul,shock_difference D b z α L hL i m h r hr]
  rfl

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.surface_integrable
#print axioms Kasumi.BuriedWeak.shock_difference
#print axioms Kasumi.BuriedWeak.contact_difference
#print axioms Kasumi.BuriedWeak.first_contact
#print axioms Kasumi.BuriedWeak.second_contact
#print axioms Kasumi.BuriedWeak.jump_surface
