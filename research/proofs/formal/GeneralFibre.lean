import GeneralActive

/-! One continuum of indistinguishable positive five-channel ledgers.
The parameter is the shift of the liquid part of the fluid heating. -/
noncomputable section
namespace Kasumi.General.Active
open Coupled Set

abbrev Mixed := Flow Bool Vec ((Unit ⊕ Bool) ⊕ Hidden.I)

variable (p : Flow Bool Vec (Unit ⊕ Bool)) (φ : Scalar) (M D : ℝ)

def amp (u : ℝ) := Real.sqrt (u / (2 * p.geo.window φ))

def family (u : ℝ) : Mixed := p.overlay (amp p φ u) (amp p φ (D-u)) M

/-- Thermal density of the additional liquid pair at a single instant. -/
def sensor (x : X) (a : Mixed) :=
  ∑ r : Bool, (a.field false (.inr (0, r))).thermal 0 x

variable {φ D}

theorem square (w : 0 < p.geo.window φ) (u : ℝ) (hu : 0 ≤ u) :
    2 * (amp p φ u)^2 * p.geo.window φ = u := by
  rw [amp, Real.sq_sqrt (by positivity), mul_comm 2, mul_assoc]
  exact div_mul_cancel₀ _ (mul_pos zero_lt_two w).ne'

theorem level (w : 0 < p.geo.window φ) (u : ℝ) (hu : u ∈ Icc 0 D) :
    (amp p φ u)^2 + (amp p φ (D-u))^2 = D / (2 * p.geo.window φ) := by
  have hv := sub_nonneg.mpr hu.2
  have hn := hu.1
  rw [amp, amp, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
  ring

theorem reading (w : 0 < p.geo.window φ) (u : ℝ) (x : X) (hu : u ∈ Icc 0 D) :
    sensor x (family p φ M D u) = 2 + (x 0 / p.geo.window φ) * u := by
  have he : sensor x (family p φ M D u) = 2 + 2 * (amp p φ u)^2 * x 0 := by
    simp +decide [sensor, family, Flow.overlay, Bulk.Field.thermal, Bulk.Field.mass, Hidden.mix,
      Shear.field, Hidden.slope, Fintype.sum_bool]
    ring
  rw [he, amp, Real.sq_sqrt (div_nonneg hu.1 (by positivity))]
  field_simp
  ring

theorem indistinguishable (w : 0 < p.geo.window φ) (d : Readouts)
    (u v : ℝ) (hu : u ∈ Icc 0 D) (hv : v ∈ Icc 0 D) :
    let a := family p φ M D u
    let b := family p φ M D v
    Matched a b ∧ a.snapshot = b.snapshot ∧ a.reversible φ = b.reversible φ ∧
    a.outflow φ = b.outflow φ ∧
    ∀ i, i ≠ 2 → i ≠ 3 → a.eight φ d i = b.eight φ d i :=
  ⟨matched_materials p _ _ _ _ _, locked p φ d M
    ((level p w u hu).trans (level p w v hv).symm)⟩

theorem allocation (h : Admissible p φ) (w : 0 < p.geo.window φ)
    (d : Readouts) (u : ℝ) (hu : u ∈ Icc 0 D) :
    let a := family p φ M D u
    a.eight φ d 2 = p.eight φ d 2 + u ∧
    a.eight φ d 3 = p.eight φ d 3 + 2*D - u := by
  dsimp only [family]
  rw [overlay_fluid _ _ _ h.test h.finite, overlay_solid _ _ _ h.test h.finite]
  exact ⟨congrArg _ (square p w u hu.1), by
    linarith only [square p w u hu.1, square p w (D-u) (sub_nonneg.mpr hu.2)]⟩

theorem realized (h : Admissible p φ) (n : ∀ x, 0 ≤ φ x) (w : 0 < p.geo.window φ)
    (lit : Lit p φ) (hD : 0 < D) (d : Readouts) (u : ℝ) (hu : u ∈ Icc 0 D) :
    let a := family p φ M D u
    Admissible a φ ∧ WeakSystem a φ ∧
    (∀ i, physical i → 0 < a.eight φ d i) ∧
    (∑ i, a.eight φ d i) = d.stopped + a.outflow φ - a.reversible φ := by
  have f := admissible_overlay h (amp p φ u) (amp p φ (D-u)) M
  exact ⟨f, weak_system f.localLaws f.traces f.test f.finite,
    all_positive h n w lit d _ _ _ (by rw [level p w u hu]; positivity),
    eight_balance f.localLaws f.test f.finite d⟩

theorem continuum (q : Shock.Strength) (Y Z t : ℝ) (ht : 0 < t)
    (hD : 0 < D) (d : Readouts) :
    let g := base q M Y Z
    ∃ ψ, (∀ x, 0 ≤ ψ x) ∧ tsupport ψ ⊆ region q M ∧ ψ (Shock.event q M t) = 1 ∧
      0 < g.geo.window ψ ∧ ∀ u ∈ Icc 0 D,
      let a := family g ψ M D u
      Admissible a ψ ∧ WeakSystem a ψ ∧ (∀ i, physical i → 0 < a.eight ψ d i) ∧
      a.eight ψ d 2 = g.eight ψ d 2 + u ∧ a.eight ψ d 3 = g.eight ψ d 3 + 2*D-u ∧
      sensor (Shock.event q M t) a = 2 + (t / g.geo.window ψ) * u ∧
      ∀ v ∈ Icc 0 D, let b := family g ψ M D v
      Matched a b ∧ a.snapshot = b.snapshot ∧ a.reversible ψ = b.reversible ψ ∧
      a.outflow ψ = b.outflow ψ ∧
      ∀ i, i ≠ 2 → i ≠ 3 → a.eight ψ d i = b.eight ψ d i := by
  obtain ⟨ψ,h,n,s,e,w,l⟩ := sample q M Y Z t ht
  refine ⟨ψ,n,s,e,w,fun u hu => ?_⟩
  obtain ⟨f,k,r,_⟩ := realized _ M h n w l hD d u hu
  obtain ⟨hf,hs⟩ := allocation _ M h w d u hu
  exact ⟨f,k,r,hf,hs,by rw [reading _ _ w _ _ hu, (Shock.position q M t).1],
    fun v hv => indistinguishable _ M w d u v hu hv⟩

end Kasumi.General.Active
#print axioms Kasumi.General.Active.square
#print axioms Kasumi.General.Active.level
#print axioms Kasumi.General.Active.reading
#print axioms Kasumi.General.Active.indistinguishable
#print axioms Kasumi.General.Active.allocation
#print axioms Kasumi.General.Active.realized
#print axioms Kasumi.General.Active.continuum
