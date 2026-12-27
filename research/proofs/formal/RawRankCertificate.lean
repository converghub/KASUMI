import RawRankBound

/-! Two endpoint tests also certify a sufficient stopping rule for attaining the exact optimal loss. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

variable (h : Endpoint o S J grid η a)
include h

theorem guaranteed :
    Guarantee D g y₀ α L hL o grid η (emit o J grid η) (Conforms (a:=a) D g y₀ α o S) := by
  obtain ⟨U,hu,hp⟩ := (conforms_iff D g y₀ α h.base S _).mp h.ends.lower.legal
  have hv : Buried.product U∈Fiber.interval (emit o J grid η).finding.window :=
    ⟨hp.le,hp.ge⟩
  refine ⟨h.base.model,h.integrator.schedule,h.time,iff_of_true rfl ⟨U,hu⟩,
    fun _ => ⟨U,hu,hv⟩,h.integrator.closure,?_,?_⟩
  · intro A ha
    have hn : 0<A.points.length := by rw [ha.1.1];have := h.base.length;omega
    exact ⟨between_extrema h.ends ((conforms_iff D g y₀ α h.base S _).mpr ⟨A,ha,rfl⟩),
      BuriedFV.complete D α L hL g A hn h.integrator.schedule,
      direct_enclosure D g y₀ α L hL h ha,entire_bound D g y₀ α L hL h ha⟩
  intro _ K E he
  have hp' : (0:ℝ)<η := by exact_mod_cast h.positive
  exact (relative_cost D g y₀ α L hL h hu K E he).trans (by linarith only [hp'])

theorem sharp_report (hk : η≤2*(emit o J grid η).heatRadius) :
    (emit o J grid η).joint=(emit o J grid η).heatRadius := by
  have hh := h.integrator.tolerance.2
  have hu : (emit o J grid η).solution.solverRadius≤(emit o J grid η).heatRadius := by
    linarith only [hk,hh]
  exact max_eq_left hu

omit h in
def compareRiskQ (r : Summary) (R : ℚ) : Ordering :=
  if r.heatRadius<R then .lt else if r.heatRadius=R then .eq else .gt

omit h in
theorem comparisons (r : Summary) (R : ℚ) : Says r.heatRadius R (compareRiskQ r R) := by
  rw [compareRiskQ]
  split
  · rw [Says]; exact_mod_cast (show r.heatRadius<R from ‹_›)
  split
  · rw [Says]; exact_mod_cast (show r.heatRadius=R from ‹_›)
  rw [Says]; exact_mod_cast (show R<r.heatRadius from lt_of_le_of_ne (not_lt.mp ‹_›) (Ne.symm ‹_›))

end Kasumi.RawRank
#print axioms Kasumi.RawRank.guaranteed
#print axioms Kasumi.RawRank.sharp_report
#print axioms Kasumi.RawRank.comparisons
