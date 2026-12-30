import ImpactEntropicSpectrum
import ImpactEntropicCalibration

/-! The shot-only condition for complete recovery is exact on actual
liquid and solid runs. Its failure allows an open interval of pairs
and exactly two hiding receiver densities per pair. The receiver EOS
can be prescribed as long as its effective pressure is positive. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo Set

def probeSuffices (C : Controls) (o : Shot) (A : StiffPhase.EOS) :=
  ∀ (a b : Fluid) (S T : Stack) (u : Window S) (v : Window T),
    Aligned C.d o a b u v → onControls C S u → onControls C T v → S.liquid.g = A →
    S.arrive = T.arrive →
    Solution.production C.d u (probe u) 0 = Solution.production C.d v (probe v) 0 →
    Recovered C.d u v

def captureSuffices (C : Controls) (o : Shot) (A : StiffPhase.EOS) :=
  ∀ (a b : Fluid) (S T : Stack) (u : Window S) (v : Window T),
    Aligned C.d o a b u v → onControls C S u → onControls C T v → S.liquid.g = A →
    record C.d u = record C.d v → Solution.production C.d u = Solution.production C.d v →
    (Solution.ledger C.d u).front = (Solution.ledger C.d v).front

variable {o : Shot} {A : StiffPhase.EOS} {C : Controls}

theorem probe_sufficient (h : identifies o) (C : Controls) (A : StiffPhase.EOS) :
    probeSuffices C o A := by
  intro a b S T u v q _ _ _ he h₁
  have hp := (probe_equivalent q he).mp h₁
  exact q.recovery_iff.mpr (h a b q.first q.second ((full_test q he).mp hp))

theorem capture_sufficient (h : probeSuffices C o A) : captureSuffices C o A := by
  intro a b S T u v q hS hT hA hr hp
  have he : S.arrive = T.arrive := congrArg Capture.arrival hr
  have k := h a b S T u v q hS hT hA he ((probe_equivalent q he).mpr hp)
  exact congrArg Balance.Ledger.front k.ledger

theorem capture_necessary (hp : 0 < o.p + A.pInf) (h : captureSuffices C o A) :
    identifies o := by
  by_contra hn
  obtain ⟨hl,hr⟩ := (nonidentifying_iff o).mp hn
  obtain ⟨a,b,ha,hb,hg,he,_⟩ := collision hl hr
  obtain ⟨S,T,u,v,q,k,hR,_,hS,hT,hm⟩ :=
    matched_run ha hb hg he rfl (tuned_impedance A hp o.rise o.Z_pos) C
  exact k.gap.ne (h a b S T u v q hS hT (by rw [hR]; rfl) hm k.all_entries)

theorem complete_iff (C : Controls) (hp : 0 < o.p + A.pInf) :
    (probeSuffices C o A ↔ captureSuffices C o A) ∧
    (probeSuffices C o A ↔ identifies o) ∧
    (probeSuffices C o A ↔ bend (halfWidth o) ≤ 0 ∨
      0 < o.p ∧ 0 ≤ intercept (halfWidth o) (edge o)) := by
  have hi : probeSuffices C o A ↔ identifies o :=
    ⟨fun h => capture_necessary hp (capture_sufficient h),fun h => probe_sufficient h C A⟩
  exact ⟨⟨capture_sufficient,fun h => hi.mpr (capture_necessary hp h)⟩,hi,
    hi.trans (identifies_iff o)⟩

theorem failure_spectrum (h : ¬ identifies o) (R : Fluid) (hr : R.p = o.p) :
    let ρ₀ := required R o.d o.piston
    lowerOverlap o < upperOverlap o ∧ ∀ s ∈ Ioo (lowerOverlap o) (upperOverlap o),
      ∃ a b : Fluid, a.g.γ < b.g.γ ∧ solutions o s = {a,b} ∧ a.heat o.d < b.heat o.d ∧
      ∃ ρ₁ ∈ Ioo 0 (ρ₀/4), ∀ D : Controls, ∀ ρ, ∀ hp : 0 < ρ,
        (matched D o a b (receiver R ρ hp) ↔ ρ = ρ₀) ∧
        (unmatched D o a b (receiver R ρ hp) ↔ ρ = ρ₁) := by
  obtain ⟨hl,hu⟩ := double_interval h
  refine ⟨hl,fun s hs => ?_⟩
  obtain ⟨a,b,hg,he,hh⟩ := hu s hs
  have ha : a ∈ solutions o s := by rw [he]; simp
  have hb : b ∈ solutions o s := by rw [he]; simp
  have hc := (production_order ha.1 hb.1 hg).2.1.mp (ha.2.trans hb.2.symm)
  obtain ⟨r,h₁,h₂⟩ := density_spectrum ha.1 hb.1 hg hr
  refine ⟨a,b,hg,he,hh,r,h₁,fun D ρ hp => ?_⟩
  simpa only [hc,true_and] using h₂ D ρ hp

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.probe_sufficient
#print axioms Kasumi.Impact.Entropic.capture_sufficient
#print axioms Kasumi.Impact.Entropic.capture_necessary
#print axioms Kasumi.Impact.Entropic.complete_iff
#print axioms Kasumi.Impact.Entropic.failure_spectrum
