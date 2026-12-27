import BuriedWeakAnyMach

/-! An ordinary pressure integral over a fixed-width, co-moving half-interval gives the same information as the local weak measurement. The interval does not need to conform to the shock or contacts. -/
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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (k : Index T) (B : Rect) (r : ℝ) (t₀ t₁ : ℝ)

def aperture (D c r t l : ℝ) (p : ℝ → ℝ) := ∫ x in (0:ℝ)..l, p (lab D c r t x)

def measurePressure (t z l : ℝ) (i : I) (j : ℕ) :=
  aperture P.D (site ξ j) r t l (fun X => (stateAt P T ξ t X z i).p)

theorem active_pressure (h : Admits a p) (ht : t ∈ times a) :
    (active P h r t x).p = if x ≤ core a p t then p else 1 := by
  obtain ⟨_,hh,hh',_⟩ := partition h ht
  by_cases hx : x ≤ core a p t
  · rw [active,if_pos (hx.trans (hh.trans hh').le),if_pos (hx.trans hh.le),
      if_pos hx,if_pos hx]
    rfl
  rw [if_neg hx,active]
  split_ifs <;> rfl

theorem pressure_on_ray (hr : r^2=1) (ht : t ∈ times a) (hx : 0 < x) (he : x ≤ 2)
    (z : ℝ) (i : I) :
    (stateAt P T ξ t (lab P.D (site ξ k.val) r t x) z i).p =
      if x ≤ core a (T.points.get k) t then j i*T.points.get k else j i := by
  rcases he.lt_or_eq with he|he
  case inr =>
    subst x
    rw [if_neg (show ¬(2:ℝ) ≤ core a (T.points.get k) t by
      linarith only [(narrow (ok T k) ht).2])]
    rcases sq_eq_one_iff.mp hr with hs|hs
    · rw [hs,lab,one_mul,edge_right,state_boundary P T ξ ht z _ k.isLt]
      exact mul_one _
    rw [hs,lab,neg_one_mul,←sub_eq_add_neg,edge_left,
      state_boundary P T ξ ht z _ k.isLt.le]
    exact mul_one _
  let e : Event := ((t,lab P.D (site ξ k.val) r t x),(0,z))
  have h₁ : radialAt P (site ξ k.val) r e = x := by
    simp only [e,radialAt,offset,lab,add_sub_cancel_left,←mul_assoc,←sq,hr,one_mul]
  change (eventState P T ξ e i).p = _
  rw [local_branch P T ξ k r e hr (h₁.symm ▸ hx) (h₁.symm ▸ he),h₁]
  change j i*(active P (ok T k) r t x).p = _
  rw [active_pressure P r (ok T k) ht]
  split <;> simp

theorem aperture_integral (hr : r^2=1) (ht : t ∈ times a) (z l : ℝ)
    (hl : 1/4 ≤ l) (hh : l ≤ 2) (i : I) :
    IntegralAt (fun x => (stateAt P T ξ t (lab P.D (site ξ k.val) r t x) z i).p)
      0 l (j i*l+j i*(T.points.get k+3)*lag a t) := by
  let p := T.points.get k
  let v := core a p t
  have hv : 0 < v := (partition (ok T k) ht).1
  have hm : v ≤ l := (narrow (ok T k) ht).2.trans hl
  let F := fun x => (stateAt P T ξ t (lab P.D (site ξ k.val) r t x) z i).p
  have hi (c a b : ℝ) : IntegralAt (fun _ => c) a b ((b-a)*c) :=
    ⟨intervalIntegrable_const,by rw [intervalIntegral.integral_const,smul_eq_mul]⟩
  have hs : IntegralAt F 0 l ((v-0)*(j i*p)+(l-v)*j i) := by
    apply graft hv.le hm (hi _ _ _) (hi _ _ _)
    · intro x h
      exact ((pressure_on_ray P T ξ k r hr ht h.1 (h.2.trans (hm.trans hh)) z i).trans
        (if_pos h.2)).symm
    intro x h
    exact ((pressure_on_ray P T ξ k r hr ht (hv.trans h.1) (h.2.trans hh) z i).trans
      (if_neg (not_le.mpr h.1))).symm
  refine ⟨hs.finite,?_⟩
  change (∫ x in (0:ℝ)..l, F x) = _
  rw [hs.result]
  unfold v p
  linear_combination j i*(inside (ok T k) t).2

theorem aperture_exact (hr : r^2=1) (ht : t ∈ times a) (z l : ℝ)
    (hl : 1/4 ≤ l) (hh : l ≤ 2) (i : I) :
    measurePressure P T ξ r t z l i k.val =
      j i*l+j i*(T.points.get k+3)*lag a t :=
  (aperture_integral P T ξ k r hr ht z l hl hh i).result

def physicalReading (t z l : ℝ) (i : I) (j : ℕ) :=
  aperture P.D (site ξ j) r t l (fun X => FrontHeat.p (g P.L P.hL i) (stateAt P T ξ t X z i))

theorem physical_aperture (hr : r^2=1) (ht : t ∈ times a) (z l : ℝ)
    (hl : 1/4 ≤ l) (hh : l ≤ 2) (i : I) :
    physicalReading P T ξ r t z l i k.val + l*P.L i =
      measurePressure P T ξ r t z l i k.val := by
  have hf := (aperture_integral P T ξ k r hr ht z l hl hh i).finite
  unfold physicalReading aperture FrontHeat.p
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]
  exact sub_add_cancel _ _

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.active_pressure
#print axioms Kasumi.BuriedWeak.pressure_on_ray
#print axioms Kasumi.BuriedWeak.aperture_integral
#print axioms Kasumi.BuriedWeak.aperture_exact
#print axioms Kasumi.BuriedWeak.physical_aperture
