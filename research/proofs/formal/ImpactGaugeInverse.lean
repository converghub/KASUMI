import ImpactGaugeError
import ImpactGaugeHeat
import ImpactGaugeWitness

/-! Two pressure gauges, one unknown gas. The first pass may be reused
as a prior for the second. The final enclosure has a two-sided guarantee
in measurement space, with separate contributions from the real hull
rounding and unresolved velocity signs. Bracketed existence, exact
algebraic feasibility, and mere survival remain distinct. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def gaugeError (o : Shot) (L : Load) (x ε d r : ℝ) :=
  max (testError o ⟨L,x-ε,true⟩ d r) (testError o ⟨L,x+ε,false⟩ d r)

variable {o : Shot} {a : Fluid} {L R : Load} {x y ε d e r : ℝ}
variable {tests : List Test} {available again : Test → Bool} {bs cs : List Cell}

theorem reading_error (h : Restrict o available tests bs cs d) (ha : Fits o a)
    (hc : covers cs a.g.γ) (hs : constraints L x x ε ⊆ tests)
    (hr : rounding (reduceTests o available tests) a.g.γ ≤ r) :
    |(incident o a).star L-x| ≤ ε + gaugeError o L x ε d r := by
  have hl := restrict_error h ha hc
    (hs (show (⟨L,x-ε,true⟩ : Test) ∈ constraints L x x ε by simp [constraints])) hr
  have hu := restrict_error h ha hc
    (hs (show (⟨L,x+ε,false⟩ : Test) ∈ constraints L x x ε by simp [constraints])) hr
  have h₁ : x-ε-(incident o a).star L ≤ gaugeError o L x ε d r := hl.trans (le_max_left _ _)
  have h₂ : (incident o a).star L-(x+ε) ≤ gaugeError o L x ε d r := hu.trans (le_max_right _ _)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

/-- The inner and outer statements refer to the same physical gas. Neither
the sweep ratio nor an impedance separation assumption is needed here. -/
theorem two_gauge_enclosure
    (one : Restrict o available (constraints L x x ε) (prior o) bs d)
    (both : Restrict o again (constraints L x x ε ++ constraints R y y ε) bs cs e)
    (ha : Fits o a) :
    let w := reduceTests o again (constraints L x x ε ++ constraints R y y ε)
    let δ := rounding w a.g.γ
    (|(incident o a).star L-x| ≤ ε ∧ |(incident o a).star R-y| ≤ ε → covers cs a.g.γ) ∧
    (covers cs a.g.γ → covers bs a.g.γ ∧
      |(incident o a).star L-x| ≤ ε + gaugeError o L x ε e δ ∧
      |(incident o a).star R-y| ≤ ε + gaugeError o R y ε e δ) := by
  intro w δ
  constructor
  · rintro ⟨hx,hy⟩
    exact (repeated_readings one both ha hx hy).2
  · intro hc
    exact ⟨(restrict_residual both ha.allowed hc).1,
      reading_error both ha hc (fun _ ht => List.mem_append_left _ ht) (le_refl δ),
      reading_error both ha hc (fun _ ht => List.mem_append_right _ ht) (le_refl δ)⟩

theorem two_gauge_exact
    (one : Restrict o available (constraints L x x ε) (prior o) bs d)
    (both : Restrict o again (constraints L x x ε ++ constraints R y y ε) bs cs 0)
    (ha : Fits o a)
    (hr : rounding (reduceTests o again (constraints L x x ε ++ constraints R y y ε)) a.g.γ = 0) :
    covers cs a.g.γ ↔ |(incident o a).star L-x| ≤ ε ∧ |(incident o a).star R-y| ≤ ε := by
  obtain ⟨hi,ho⟩ := two_gauge_enclosure one both ha
  refine ⟨fun hc => ?_,hi⟩
  simpa [hr,gaugeError,testError] using (ho hc).2

/-- The same inclusion applies when a simulated observation itself has
a closed enclosure. No equality between its displayed center and the
mathematical pressure is required. -/
theorem simulated_readings {l₁ r₁ l₂ r₂ : ℝ}
    (one : Restrict o available (constraints L l₁ r₁ ε) (prior o) bs d)
    (both : Restrict o again (constraints L l₁ r₁ ε ++ constraints R l₂ r₂ ε) bs cs e)
    (ha : Fits o a) (he : 0 ≤ ε)
    (hx : (incident o a).star L ∈ Icc l₁ r₁) (hy : (incident o a).star R ∈ Icc l₂ r₂) :
    covers bs a.g.γ ∧ covers cs a.g.γ := by
  apply repeated_cover one both
  rw [compatible_iff]
  refine ⟨a,ha,rfl,?_⟩
  rw [List.forall_mem_append,measurement_iff,measurement_iff]
  exact ⟨⟨(sub_le_self _ he).trans hx.1,hx.2.trans (le_add_of_nonneg_right he)⟩,
    ⟨(sub_le_self _ he).trans hy.1,hy.2.trans (le_add_of_nonneg_right he)⟩⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.reading_error
#print axioms Kasumi.Impact.Gauge.two_gauge_enclosure
#print axioms Kasumi.Impact.Gauge.two_gauge_exact
#print axioms Kasumi.Impact.Gauge.simulated_readings
