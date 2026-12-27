import BuriedWeakCoordinates

/-! One strip, in the laboratory weak form. F denotes the flux relative to the translating tile, F+D U the laboratory flux. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
structure Flow where
  U : Scalar
  F : Scalar
  S : Scalar

def Solves (J : Set ℝ) (Q : Flow) : Prop :=
  ∃ A B : Jet J, A.val=Q.U ∧ B.val=Q.F ∧
    ∀ t ∈ J, ∀ x, A.dt t x+B.dx t x = Q.S t x

variable {J : Set ℝ} {t₀ t₁ : ℝ} (D c r : ℝ) (φ : Test)

def integrand (Q : Flow) (t x : ℝ) :=
  Q.U t (r*x)*φ.dt t (lab D c r t x) +
  (Q.F t (r*x)+D*Q.U t (r*x))*φ.dx t (lab D c r t x) +
  Q.S t (r*x)*φ.val t (lab D c r t x)

def sectionAt (l u : Wall) (Q : Flow) (t : ℝ) :=
  ∫ x in l.pos t..u.pos t, Q.U t (r*x)*φ.val t (lab D c r t x)

def normalRate (r : ℝ) (w : Wall) (Q : Flow) (t : ℝ) :=
  r*Q.F t (r*w.pos t)-w.speed*Q.U t (r*w.pos t)

def surface (t₀ t₁ : ℝ) (w : Wall) (Q : Flow) :=
  ∫ t in t₀..t₁, normalRate r w Q t*φ.val t (lab D c r t (w.pos t))

def strip (t₀ t₁ : ℝ) (l u : Wall) (Q : Flow) :=
  twoD l u t₀ t₁ (integrand D c r φ Q) +
    sectionAt D c r φ l u Q t₀-sectionAt D c r φ l u Q t₁

variable {Q : Flow}

theorem normal_form (A B : Jet J) (hA : A.val=Q.U) (hB : B.val=Q.F)
    (w : Wall) (t : ℝ) :
    relative (weighed D c r φ A) (current D c r φ B) w t =
      normalRate r w Q t*φ.val t (lab D c r t (w.pos t)) := by
  rw [relative,current,val_mul,val_const,weighed_val,weighed_val,hA,hB,normalRate]
  ring

theorem weak_strip (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ J)
    (l u : Wall) (hQ : Solves J Q) :
    strip D c r φ t₀ t₁ l u Q =
      surface D c r φ t₀ t₁ u Q - surface D c r φ t₀ t₁ l Q := by
  obtain ⟨A,B,hA,hB,hP⟩ := hQ
  have H := gauss l u (weighed D c r φ A) (current D c r φ B) ht hj
  have Z :
      twoD l u t₀ t₁ (fun t x => (weighed D c r φ A).dt t x+(current D c r φ B).dx t x) =
      twoD l u t₀ t₁ (integrand D c r φ Q) := by
    apply twoD_congr _ _ ht
    intro t h x
    rw [weighted_derivative _ _ _ _ _ _ _ _ hr,hP _ (hj h),hA,hB]
    rfl
  rw [Z] at H
  simp only [normal_form D c r φ A B hA hB,weighed_val,hA] at H
  unfold strip sectionAt surface
  linarith only [H]

theorem surface_congr {P : Flow} (w : Wall) (ht : t₀ ≤ t₁)
    (h : ∀ t ∈ Icc t₀ t₁, normalRate r w Q t=normalRate r w P t) :
    surface D c r φ t₀ t₁ w Q=surface D c r φ t₀ t₁ w P := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  simp only [h t ht']

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.normal_form
#print axioms Kasumi.BuriedWeak.weak_strip
#print axioms Kasumi.BuriedWeak.surface_congr
