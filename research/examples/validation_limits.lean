import coupled_validation
import stress_shift
import open_twins

/-! The scope of a continuum error certificate. A full-space field bound
would also bound one interior value. Even giving the estimator all eight
readings on every test, all other fields, all initial/side data and the full
aggregate thermal and total energy currents does not suffice for that value
in the open system. Restricting to a validated chart matters. -/
noncomputable section
namespace Kasumi.General.Scope
open Coupled Twins

abbrev State := Flow Bool Vec Label

structure Observations (s : ℝ) where
  rest : State
  values : Bool → Label → {x : X // BoxPulse.data s x} → ℝ × Vec
  thermal : Bool → Current
  total : Bool → Current
  readings : Scalar → Readouts → Fin 8 → ℝ

def observe (s : ℝ) (p : State) : Observations s where
  rest := {p with field := fun c i => {p.field c i with e := 0, q := 0}}
  values c i x := ((p.field c i).e x, (p.field c i).q x)
  thermal := p.sumCurrent Bulk.Field.thermal
  total := p.sumCurrent Bulk.Field.total
  readings := p.eight

variable (q : Shock.Strength) (M Y Z : ℝ)

theorem identical (a : ℝ) :
    observe (M-q.Q) (other a q M Y Z) = observe (M-q.Q) (base q M Y Z) := by
  have e := indistinguishable a q M Y Z 0 ⟨0,0,0⟩
  have hv : (observe (M-q.Q) (other a q M Y Z)).values =
      (observe (M-q.Q) (base q M Y Z)).values := by
    funext c i x
    obtain ⟨he,hf⟩ := same a q M Y Z x.property c i
    exact Prod.ext he hf
  have h : (other a q M Y Z).eight = (base q M Y Z).eight :=
    funext fun ψ => funext fun d => (indistinguishable a q M Y Z ψ d).2.2
  unfold observe at hv ⊢
  dsimp only at hv
  rw [hv, e.1, e.2.1, h]
  rfl

/-- Every finite proposed radius fails, even if the center and radius can
both depend nonlinearly on all observations. The gas has the prescribed Mach
number and tangential vorticity. No bulk equation of state or heat-flux law
is required by Solution. The unbounded-amplitude case has no energy floor. -/
theorem obstruction (hM : 0 ≤ M)
    (predict bound : Observations (M-q.Q) → ℝ) :
    ∃ (p : State) (φ : Scalar), Admissible p φ ∧ Validation.Balances p ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ d j, physical j → 0 < p.eight φ d j) ∧
      let i : Label := .inl (.inl ())
      let x := Shock.event q M 1
      let obs := observe (M-q.Q) p
      Shock.mach (p.field false i) (p.entropy false i) x = M ∧
      Shock.curl (p.field false i) x = ![0,Y,Z] ∧
      obs = observe (M-q.Q) (base q M Y Z) ∧
      BoxPulse.probe (M-q.Q) ∈ p.geo.cell true ∧
      bound obs < |energy p (M-q.Q) - predict obs| := by
  let y := observe (M-q.Q) (base q M Y Z)
  obtain ⟨a, bad⟩ := no_uniform_bound q M Y Z (predict y) (bound y)
  obtain ⟨φ, nonneg, _, _, pos, all⟩ := family q M Y Z
  obtain ⟨h, _, _, he, _⟩ := all a
  obtain ⟨hm, _, hc, _⟩ := mach_and_curl a q M Y Z 1 hM
  refine ⟨other a q M Y Z, φ, h, ?_, nonneg, ?_, hm, hc, identical q M Y Z a,
    location q M Y Z, ?_⟩
  · intro ψ t f
    exact ⟨weak_system h.localLaws h.traces t f, fun d =>
      ⟨eight_balance h.localLaws t f d, fun hn i hi => physical_sign h.localLaws hn d i hi⟩⟩
  · intro d i hi
    rw [he]
    exact pos d i hi
  · rw [identical]
    exact bad

end Kasumi.General.Scope
#print axioms Kasumi.General.Scope.identical
#print axioms Kasumi.General.Scope.obstruction
