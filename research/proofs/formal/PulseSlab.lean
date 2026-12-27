import Pulse
import FiveTerms

/-! A shear wave arriving at the interface at time t has an additional
curl contribution -C'(t)/u. The background slip and the incoming wave
have distinct transmission factors. The latter mode costs no extra
irreversible heat in this Euler model. -/
noncomputable section
namespace Kasumi.PulseSlab
open Real Finset SlipShock SlipLink Slab MovingPatch Pulse
open Amplify (Side Z planar)
open PhaseDrag (Law)
variable {a b l d r z x : ℝ} (hz : 0 < z) (hb : z < 1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D : ℝ)
    {C : ℝ → ℝ} (hC : Differentiable ℝ C) {h : I → I → ℝ} (hh : Law h)

include hz hb
theorem front (C : ℝ → ℝ) (h : I → I → ℝ) (t : ℝ) :
    Interface (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) t 0 := by
  refine ⟨one_pos,fun i => Or.inl ?_⟩
  simp only [pulse,Amplify.field,Amplify.base,wave,origin,sub_zero]
  exact admissible L hL D (C t) z hz hb i

theorem shock (C : ℝ → ℝ) (h : I → I → ℝ) (t : ℝ) :
    MovingPatch.heating (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) 0 t = 8*z^3/(2-z) := by
  simp only [MovingPatch.heating,planar,pulse,Amplify.field,Amplify.base,wave,origin,sub_zero,one_mul,
    SlipHeat.total L hL D (C t) z hz hb]

theorem flow (hs : Side r x) (C : ℝ → ℝ) (h : I → I → ℝ) (t : ℝ) :
    current (g L hL) (planar D) (pulse r D z C h) t x =
      (2+r*Z r z x) * (4*(1-r*Z r z x) + ∑ i,L i) := by
  simpa only [MovingPatch.current,pulse,Amplify.patch] using
    Amplify.current hz hb hs L hL D (wave r z C t x) t h

theorem rev (C : ℝ → ℝ) (h : I → I → ℝ) (t : ℝ) :
    reversible (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) 0 t =
    (2-z)*(4*(1+z)+∑ i,L i) - (2+z)*(4*(1-z)+∑ i,L i) - 8*z^3/(2-z) := by
  have hj := (MovingPatch.jump (front hz hb L hL D C h t)).1
  rw [shock hz hb,flow hz hb L hL D (.inr ⟨rfl,le_rfl⟩),
    flow hz hb L hL D (.inl ⟨rfl,le_rfl⟩),Amplify.at_zero,Amplify.at_zero] at hj
  linarith only [hj]

include hC hh in
theorem across (ht : a ≤ b) (hl : l ≤ 0) (hd : 0 ≤ d) :
    Across (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) a b l 0 d := by
  refine ⟨regular hz hb L hL D hC hh ht hl (fun _ hx => Or.inl ⟨rfl,hx.2⟩),
    regular hz hb L hL D hC hh ht hd (fun _ hx => Or.inr ⟨rfl,hx.1⟩),
    fun t _ => front hz hb L hL D C h t,?_,?_⟩
  · rw [funext (rev hz hb L hL D C h)]
    exact intervalIntegrable_const
  rw [funext (shock hz hb L hL D C h)]
  exact intervalIntegrable_const

end Kasumi.PulseSlab
#print axioms Kasumi.PulseSlab.front
#print axioms Kasumi.PulseSlab.shock
#print axioms Kasumi.PulseSlab.flow
#print axioms Kasumi.PulseSlab.rev
#print axioms Kasumi.PulseSlab.across
