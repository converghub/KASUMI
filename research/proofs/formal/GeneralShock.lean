import GeneralShockMach
import GeneralShockTest

/-! Independent laboratory and relative Mach numbers and arbitrary
tangential vorticity at a chosen front event. All derivatives in the
vorticity statement are one-sided derivatives of smooth extensions. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled
open Impact.Atlas hiding Test

def axis (t : ℝ) : Vec := ![t,0,0]

variable (q : Strength) (M Y Z t : ℝ)

def profile := exponential (-Z / q.Q) (Y / q.Q)
def sample := flow (profile q Y Z) (M-q.Q) q
def event := face (plane (M-q.Q)) (axis t)

theorem position : event q M t 0 = t ∧ event q M t 1 = (M-q.Q)*t ∧
    event q M t 2 = 0 ∧ event q M t 3 = 0 :=
  ⟨ins_other 1 ((M-q.Q)*t) (axis t) 0, ins_self 1 _ (axis t),
   ins_other 1 ((M-q.Q)*t) (axis t) 1, ins_other 1 ((M-q.Q)*t) (axis t) 2⟩

theorem normalized : (profile q Y Z).a (event q M t) = 1 := by
  obtain ⟨_,_,hy,hz⟩ := position q M t
  simp [profile, exponential, hy, hz]

theorem rotation :
    curl ((sample q M Y Z).field false ()) (event q M t) = ![0,Y,Z] ∧
    curl ((sample q M Y Z).field true ()) (event q M t) = ![0,Y/q.R,Z/q.R] := by
  have hq := q.Q_pos.ne'
  have hr := q.R_pos.ne'
  have he := normalized q M Y Z t
  unfold profile at he
  change curl (field (profile q Y Z) (M-q.Q) 1 q.Q q.up) (event q M t) = _ ∧
    curl (field (profile q Y Z) (M-q.Q) q.R (q.Q/q.R) q.down) (event q M t) = _
  unfold profile
  rw [curl_eq, curl_eq, he]
  constructor <;> funext i <;> fin_cases i <;> simp <;> field_simp <;> ring

theorem prescribed (hM : 0 ≤ M) :
    let p := sample q M Y Z
    let x := event q M t
    let b := p.field false ()
    mach b (p.entropy false ()) x = M ∧
    (b.v x 0 - (M-q.Q)) / sound (b.ρ x) (p.entropy false () x) = q.Q ∧
    curl b x = ![0,Y,Z] ∧ curl (p.field true ()) x = ![0,Y/q.R,Z/q.R] ∧
    p.shock (axis t) = q.loss :=
  ⟨lab _ _ q M hM (normalized q M Y Z t), normal_mach _ _ _ q,
    (rotation q M Y Z t).1, (rotation q M Y Z t).2, by
      rw [sample, shock]
      exact (congrArg (q.loss * ·) (normalized q M Y Z t)).trans (mul_one _)⟩

theorem realized (ht : 0 < t) :
    let p := sample q M Y Z
    ∃ φ, Admissible p φ ∧ WeakSystem p φ ∧ (∀ x, 0 ≤ φ x) ∧
      tsupport φ ⊆ {x | 0 < x 0} ∧ φ (event q M t) = 1 ∧ 0 < p.geo.window φ ∧
      0 < p.geo.sheet φ p.shock := by
  have h : event q M t ∈ {x : X | 0 < x 0} := (position q M t).1.symm ▸ ht
  obtain ⟨φ,a,n,s,e,w,b⟩ := localized (profile q Y Z) (M-q.Q) q
    (isOpen_lt continuous_const (continuous_apply 0)) (y := axis t) h
  exact ⟨φ, a, system _ _ _ a.test, n, s, e, w, b⟩

/-- Equal aggregate currents at all events with an arbitrarily prescribed
difference in the two viscous heat integrals. The gas jump and both
one-sided vorticities are those of the common sample in prescribed.
The additional shear constituents have no force exchange with the gas. -/
theorem arbitrary_gap (hM : 0 ≤ M) (ht : 0 < t) (d : Readouts)
    {D : ℝ} (hD : 0 < D) :
    let p := sample q M Y Z
    ∃ φ u, let a := p.overlay u 0 M
            let b := p.overlay 0 u M
            tsupport φ ⊆ {x | 0 < x 0} ∧ (∀ x, 0 ≤ φ x) ∧ φ (event q M t) = 1 ∧
            Admissible a φ ∧ Admissible b φ ∧ WeakSystem a φ ∧ WeakSystem b φ ∧
            Matched a b ∧ a.snapshot = b.snapshot ∧
            a.reversible φ = b.reversible φ ∧ a.outflow φ = b.outflow φ ∧
            0 < a.eight φ d 0 ∧
            (∀ i, i ≠ 2 → i ≠ 3 → a.eight φ d i = b.eight φ d i) ∧
            a.eight φ d 2 - b.eight φ d 2 = D ∧ a.eight φ d 3 - b.eight φ d 3 = -D := by
  let p := sample q M Y Z
  obtain ⟨φ,h,_,n,s,e,w,k⟩ := realized q M Y Z t ht
  let L := D / (2 * p.geo.window φ)
  have hw : 0 < 2 * p.geo.window φ := mul_pos zero_lt_two w
  have hl : 0 ≤ L := (div_pos hD hw).le
  obtain ⟨ha,hb,wa,wb,mat,obs,co,fl,rest,li,so,_⟩ := witnesses h d M hM hl
  have eq : 2 * L * p.geo.window φ = D := by
    rw [mul_comm 2, mul_assoc]
    exact div_mul_cancel₀ _ hw.ne'
  refine ⟨φ, Real.sqrt L, s, n, e, ha, hb, wa, wb, mat, obs, co, fl, ?_, rest, li.trans eq, ?_⟩
  · change 0 < p.geo.sheet φ (p.overlay (Real.sqrt L) 0 M).shock
    rw [(overlay_sheets p (Real.sqrt L) 0 M).2.1]
    exact k
  · rw [so, neg_mul, neg_mul]
    exact congrArg Neg.neg eq

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.position
#print axioms Kasumi.General.Shock.normalized
#print axioms Kasumi.General.Shock.rotation
#print axioms Kasumi.General.Shock.prescribed
#print axioms Kasumi.General.Shock.realized
#print axioms Kasumi.General.Shock.arbitrary_gap
