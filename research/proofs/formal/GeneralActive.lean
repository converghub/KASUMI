import GeneralShock
import GeneralSlide
import GeneralJoin

/-! A moving gas shock, a frictional sheet with mutual drag and
viscoelastic shear. The three subsystems share a cut but each has
its own material labels and no pair forces across subsystems. -/
noncomputable section
namespace Kasumi.General.Active
open Coupled MeasureTheory
open Impact.Atlas hiding Test

variable (q : Shock.Strength) (M Y Z : ℝ) {φ : Scalar}

def base := (Shock.sample q M Y Z).join (Slide.flow (M-q.Q))

def region := {x : X | 0 < x 0 ∧ |Slide.distance (M-q.Q) x| < 1}

theorem open_region : IsOpen (region q M) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt ((continuous_apply 1).sub (continuous_const.mul (continuous_apply 0))).abs
      continuous_const)

theorem present (t : ℝ) (ht : 0 < t) : Shock.event q M t ∈ region q M := by
  obtain ⟨h,k,_⟩ := Shock.position q M t
  simp [region, Slide.distance, h, k, ht]

theorem admissible (t : Test (base q M Y Z).geo.zone φ) :
    Admissible (base q M Y Z) φ :=
  joined_admissible _ _ rfl (Shock.admissible _ _ _ t) (Slide.admissible _ t)

theorem channels :
    let p := base q M Y Z
    let s := Slide.flow (M-q.Q)
    p.shock = (Shock.sample q M Y Z).shock ∧ p.slip = s.slip ∧ p.drag = s.drag ∧
      ∀ b, p.visc b = s.visc b := by
  let g := Shock.sample q M Y Z
  let a := Slide.flow (M-q.Q)
  have eq : g.geo = a.geo := rfl
  refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun c => funext fun x => ?_,
    fun b => funext fun c => funext fun x => ?_⟩
  · rw [base, (joined_surface g a eq y).2.1, Slide.shock, add_zero]
  · rw [base, (joined_surface g a eq y).2.2]
    simp [a, g, Shock.sample, Shock.slip_zero]
  · rw [base, (joined_bulk g a c x).2.1]
    simp [a, g, Shock.sample, Shock.drag_zero]
  · rw [base, (joined_bulk g a c x).2.2 b]
    simp [a, g, Shock.sample, Shock.visc_zero]

def Lit (p : Flow Bool Vec (Unit ⊕ Bool)) (φ : Scalar) :=
  0 < p.geo.sheet φ p.shock ∧ 0 < p.geo.body φ p.drag ∧
    0 < p.geo.body φ (p.visc false) ∧ 0 < p.geo.sheet φ p.slip

theorem sample (t : ℝ) (ht : 0 < t) :
    let p := base q M Y Z
    ∃ φ, Admissible p φ ∧ (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ region q M ∧
      φ (Shock.event q M t) = 1 ∧ 0 < p.geo.window φ ∧ Lit p φ := by
  obtain ⟨ψ,h,n,s,e,w,k⟩ := Shock.localized (Shock.profile q Y Z) (M-q.Q) q
    (open_region q M) (y := Shock.axis t) (present q M t ht)
  obtain ⟨u,v,z,a⟩ := channels q M Y Z
  have ep : 0 < ψ (face (Shock.plane (M-q.Q)) (Shock.axis t)) := e.symm ▸ one_pos
  refine ⟨ψ,admissible q M Y Z h.test,n,s,e,w,?_⟩
  unfold Lit
  rw [u,v,z,a]
  refine ⟨k,Slide.detected_drag _ h.test n ep, ?_, Slide.detected_slip _ h.test n ep⟩
  change 0 < (Slide.flow (M-q.Q)).geo.body ψ ((Slide.flow (M-q.Q)).visc false)
  rw [Slide.fluid_heat]
  exact mul_pos zero_lt_two w

variable {p : Flow Bool Vec (Unit ⊕ Bool)}

theorem all_positive (h : Admissible p φ) (n : ∀ x, 0 ≤ φ x) (w : 0 < p.geo.window φ)
    (lit : Lit p φ) (d : Readouts) (a b U : ℝ) (ha : 0 < a^2+b^2) :
    ∀ i, physical i → 0 < (p.overlay a b U).eight φ d i := by
  obtain ⟨hs,hd,hf,hl⟩ := lit
  have h₂ : 0 < (p.overlay a b U).eight φ d 2 := by
    rw [overlay_fluid _ _ _ h.test h.finite]
    exact add_pos_of_pos_of_nonneg hf (by positivity)
  have h₃ : 0 < (p.overlay a b U).eight φ d 3 := by
    rw [overlay_solid _ _ _ h.test h.finite]
    exact add_pos_of_nonneg_of_pos (physical_sign h.localLaws n d 3 (by unfold physical; decide))
      (mul_pos (by linarith only [ha, sq_nonneg b]) w)
  have h₀ : 0 < (p.overlay a b U).eight φ d 0 := by
    change 0 < p.geo.sheet φ (p.overlay a b U).shock
    rwa [(overlay_sheets p a b U).2.1]
  have h₁ : 0 < (p.overlay a b U).eight φ d 1 := by
    change 0 < p.geo.body φ (p.overlay a b U).drag
    rwa [show (p.overlay a b U).drag = p.drag from funext fun _ => funext fun _ =>
      overlay_drag p a b U _ _]
  have h₄ : 0 < (p.overlay a b U).eight φ d 4 := by
    change 0 < p.geo.sheet φ (p.overlay a b U).slip
    rwa [(overlay_sheets p a b U).2.2]
  intro i hi
  fin_cases i <;> first | assumption | simp +decide [physical] at hi

end Kasumi.General.Active
#print axioms Kasumi.General.Active.open_region
#print axioms Kasumi.General.Active.present
#print axioms Kasumi.General.Active.admissible
#print axioms Kasumi.General.Active.channels
#print axioms Kasumi.General.Active.sample
#print axioms Kasumi.General.Active.all_positive
