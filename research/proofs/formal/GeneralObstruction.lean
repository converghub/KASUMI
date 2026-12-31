import GeneralRadius
import GeneralConservative
import GeneralHidden

/-! Sharp lower bound against arbitrary postprocessing of aggregate currents.
The additional constituents have the same material assignments on both sides. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
  {p : Flow C E I} {φ : Scalar}

def Matched (a b : Flow C E I) : Prop :=
  a.geo = b.geo ∧ a.phase = b.phase ∧ a.mode = b.mode ∧ a.transfer = b.transfer ∧
  a.input = b.input ∧ ∀ c i,
    (a.field c i).W = (b.field c i).W ∧ (a.field c i).ρ = (b.field c i).ρ ∧
    (a.field c i).pressure = (b.field c i).pressure ∧ (a.field c i).q = (b.field c i).q

omit [Fintype C] [Fintype I] in
theorem matched_materials (p : Flow C E I) (a b c d M : ℝ) :
    Matched (p.overlay a b M) (p.overlay c d M) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro x (i|i)
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact Hidden.fixed_material a b M i c d M

structure Admissible (p : Flow C E I) (φ : Scalar) : Prop where
  localLaws : Solution p
  traces : Compatible p
  test : Test p.geo.zone φ
  finite : FiniteHeat p φ

variable [Nonempty I]

theorem admissible_overlay (h : Admissible p φ) (a b M : ℝ) :
    Admissible (p.overlay a b M) φ :=
  ⟨overlay_solution p a b M h.localLaws, compatible_overlay h.traces a b M, h.test,
    overlay_finite a b M h.test h.finite⟩

theorem witnesses (h : Admissible p φ) (d : Readouts) (M : ℝ) (hM : 0 ≤ M)
    {L : ℝ} (hL : 0 ≤ L) :
    let a := p.overlay (Real.sqrt L) 0 M
    let b := p.overlay 0 (Real.sqrt L) M
    Admissible a φ ∧ Admissible b φ ∧ WeakSystem a φ ∧ WeakSystem b φ ∧
    Matched a b ∧ a.snapshot = b.snapshot ∧
    a.reversible φ = b.reversible φ ∧ a.outflow φ = b.outflow φ ∧
    (∀ i, i ≠ 2 → i ≠ 3 → a.eight φ d i = b.eight φ d i) ∧
    a.eight φ d 2 - b.eight φ d 2 = 2 * L * p.geo.window φ ∧
    a.eight φ d 3 - b.eight φ d 3 = -2 * L * p.geo.window φ ∧
    ∀ c x, x 2 = 0 → ∀ r : Bool,
      Hidden.mach (a.field c (.inr (0,r))) x = M ∧
      Hidden.mach (b.field c (.inr (0,r))) x = M := by
  have e : (Real.sqrt L)^2 + (0:ℝ)^2 = (0:ℝ)^2 + (Real.sqrt L)^2 := add_comm _ _
  obtain ⟨obs, comp, flux, rest⟩ := locked p φ d M e
  have u := admissible_overlay h (Real.sqrt L) 0 M
  have v := admissible_overlay h 0 (Real.sqrt L) M
  refine ⟨u, v, weak_system u.localLaws u.traces u.test u.finite,
    weak_system v.localLaws v.traces v.test v.finite, matched_materials p _ _ _ _ _,
    obs, comp, flux, rest, ?_, ?_, ?_⟩
  · simpa +decide [Real.sq_sqrt hL] using component_error h.test h.finite d M e 2
  · simpa +decide [Real.sq_sqrt hL] using component_error h.test h.finite d M e 3
  · exact fun _ x hx r => ⟨(Hidden.liquid_mach _ _ _ x r hM hx).2,
      (Hidden.liquid_mach _ _ _ x r hM hx).2⟩

theorem estimate_limit (h : Admissible p φ) (d : Readouts) (M : ℝ) (hM : 0 ≤ M)
    {L R : ℝ} (hL : 0 ≤ L)
    (f : Flow C E (I ⊕ Hidden.I) → ℝ)
    (obs : ∀ a b, Matched a b → a.snapshot = b.snapshot → a.reversible φ = b.reversible φ →
      a.outflow φ = b.outflow φ → (∀ i, i ≠ 2 → i ≠ 3 → a.eight φ d i = b.eight φ d i) →
      f a = f b)
    (good : ∀ x y, x^2 + y^2 = L → Admissible (p.overlay x y M) φ →
      |f (p.overlay x y M) - (p.overlay x y M).eight φ d 2| ≤ R) :
    L * p.geo.window φ ≤ R := by
  obtain ⟨u, v, _, _, mm, same, co, fl, rest, gap, _⟩ := witnesses h d M hM hL
  have eq := obs _ _ mm same co fl rest
  have hi := (abs_le.mp (good (Real.sqrt L) 0 (by simp [Real.sq_sqrt hL]) u)).1
  have lo := (abs_le.mp (good 0 (Real.sqrt L) (by simp [Real.sq_sqrt hL]) v)).2
  linarith only [eq, gap, hi, lo]

theorem impossibility (h : Admissible p φ) (d : Readouts) (M : ℝ) (hM : 0 ≤ M)
    (hw : 0 < p.geo.window φ) (f : Flow C E (I ⊕ Hidden.I) → ℝ)
    (obs : ∀ a b, a.snapshot = b.snapshot → f a = f b) (R : ℝ) :
    ∃ x y, Admissible (p.overlay x y M) φ ∧
      R < |f (p.overlay x y M) - (p.overlay x y M).eight φ d 2| := by
  let L := (|R| + 1) / p.geo.window φ
  have hL : 0 ≤ L := by unfold L; positivity
  by_contra! he
  have k := estimate_limit h d M hM hL f (fun a b _ z _ _ _ => obs a b z)
    (R := R) (fun x y _ => he x y)
  rw [show L * p.geo.window φ = |R| + 1 from div_mul_cancel₀ _ hw.ne'] at k
  linarith only [k, le_abs_self R]

end Kasumi.General
#print axioms Kasumi.General.matched_materials
#print axioms Kasumi.General.admissible_overlay
#print axioms Kasumi.General.witnesses
#print axioms Kasumi.General.estimate_limit
#print axioms Kasumi.General.impossibility
