import ImpactFluxUnknown

/-! Final free-Mach certificate. The displayed enclosure and exact range are separate claims. The sharp error is conditional only on the three primary inputs, before using any optional heat measurement. -/
namespace Kasumi.Impact.CubicFlux.Certificate.Free
open Set


def check (f : Free) (s : Source) :=
  checked s && observed s f.obs && decide
    (f.hL ≤ s.B ∧ 3*s.B ≤ f.hU ∧ f.center = 2*s.B ∧ f.radius = s.B)

def Sound (f : Free) (s : Source) :=
  calibrated s ∧ ∀ a, agrees s a →
    (∀ p, data a s.u p → p.1.heat p.2 ∈ Ioo (f.hL:ℝ) f.hU) ∧
    (∀ q : ℝ, (∃! p, data a s.u p ∧ p.1.heat p.2 = q) ↔ q ∈ Ioo (s.B:ℝ) (3*s.B)) ∧
    (∀ z ε : ℝ, Guarantee a s.u z ε ↔ (f.radius:ℝ) + |z-f.center| ≤ ε) ∧
    prediction s a f.obs

theorem certify (f : Free) (s : Source) (h : check f s) : Sound f s := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hp⟩,hl,hu,hc,hr⟩ := h
  have ht := calibration hs
  refine ⟨ht,?_⟩
  intro a ha
  refine ⟨fun _ => rounded hl hu hs ha,?_,?_,prediction_valid hs ha hp⟩
  · intro q
    rw [inverse a ht.2.1,ht.2.2.2 a ha]
  intro z ε
  rw [guarantee_iff a ht.2.1,ht.2.2.2 a ha,hc,hr]
  push_cast
  rfl

end Kasumi.Impact.CubicFlux.Certificate.Free
#print axioms Kasumi.Impact.CubicFlux.Certificate.Free.certify
