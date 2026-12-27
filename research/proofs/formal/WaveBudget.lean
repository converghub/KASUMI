import PulseSlab

noncomputable section
namespace Kasumi.WaveBudget
open Real Finset SlipShock SlipLink Slab MovingPatch Pulse
open Amplify (Side Z planar)
open PhaseDrag (Law)
variable {a b l d r z x : ℝ} (hz : 0 < z) (hb : z < 1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D : ℝ)
    {C : ℝ → ℝ} (hC : Differentiable ℝ C) {h : I → I → ℝ} (hh : Law h)

include hz hb
theorem drag_eq (C : ℝ → ℝ) (h : I → I → ℝ) (a b : ℝ) (hl : l ≤ 0) (hd : 0 ≤ d) :
    (book (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) a b l 0 d).drag =
      6*(b-a)*(Z 1 z l ^2 - Z (-1) z d ^2) := by
  have he {r u v : ℝ} (hv : u ≤ v) (hi : ∀ x ∈ Set.Icc u v, Side r x) :
      quad a b u v (drag (pulse r D z C h)) =
        quad a b u v (drag (Amplify.patch r D 0 z h)) := by
    apply intervalIntegral.integral_congr
    intro t _
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hv]
    intro x hx
    change drag (Amplify.patch r D (wave r z C t x) z h) t x = _
    rw [Amplify.drag hz hb (hi _ hx),Amplify.drag hz hb (hi _ hx)]
  rw [←AmplifySlab.total_drag hz hb L hL D 0 h a b hl hd,book,book]
  exact congrArg₂ (·+·) (he (r:=1) hl fun _ hx => Or.inl ⟨rfl,hx.2⟩)
    (he (r:=-1) hd fun _ hx => Or.inr ⟨rfl,hx.1⟩)

theorem zero_change (C : ℝ → ℝ) (h : I → I → ℝ) (a b : ℝ) (hl : l ≤ 0) (hd : 0 ≤ d) :
    (book (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) a b l 0 d).change = 0 := by
  have he {r u v : ℝ} (hv : u ≤ v) (hi : ∀ x ∈ Set.Icc u v, Side r x) :
      energy (g L hL) (pulse r D z C h) u v b =
        energy (g L hL) (pulse r D z C h) u v a := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hv]
    intro x hx
    change store (g L hL) (Amplify.patch r D (wave r z C b x) z h) b x =
      store (g L hL) (Amplify.patch r D (wave r z C a x) z h) a x
    rw [Amplify.internal hz hb (hi _ hx),Amplify.internal hz hb (hi _ hx)]
  exact sub_eq_zero.mpr (congrArg₂ (·+·) (he (r:=1) hl fun _ hx => Or.inl ⟨rfl,hx.2⟩)
    (he (r:=-1) hd fun _ hx => Or.inr ⟨rfl,hx.1⟩))


theorem shock_eq (C : ℝ → ℝ) (h : I → I → ℝ) (a b l d : ℝ) :
    (book (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) a b l 0 d).shock =
      (b-a)*(8*z^3/(2-z)) := by
  simp only [book,PulseSlab.shock hz hb,intervalIntegral.integral_const,smul_eq_mul]

include hC hh in
theorem measured {J F : Type*} [Fintype J] [Fintype F]
    {S : CompareFV.Scheme J F I A} {q : ℝ → FaceHeat.State J I A} {t : ℕ → ℝ}
    {v y : ℕ → FaceHeat.State J I A} {N : ℕ}
    (ht : a < b) (hl : l < 0) (hd : 0 < d)
    (trial : CompareFV.Trial (g L hL) S q t v y N a b) :
    let B := book (g L hL) (planar D) (pulse 1 D z C h) (pulse (-1) D z C h) a b l 0 d
    let P := FiveTerms.parts S q t v y N a b B
    B.closes ∧ B.change = 0 ∧ 0 < P.shock ∧ 0 < P.friction ∧
    B.net (CompareFV.increment y N) =
       (b-a)*(8*z^3/(2-z)) + 6*(b-a)*(Z 1 z l ^2 - Z (-1) z d ^2) +
       P.space + P.time + P.iteration := by
  intro B P
  have ac := PulseSlab.across hz hb L hL D hC hh ht.le hl.le hd.le
  have hb' : B.closes := balance ac
  have h1 : P.shock = _ := shock_eq hz hb L hL D C h a b l d
  have h2 : P.friction = _ := drag_eq hz hb L hL D C h a b hl.le hd.le
  have hp := AmplifySlab.positives hz hb L hL D 0 h ht hl hd
  dsimp only at hp
  rw [AmplifySlab.total_shock hz hb,AmplifySlab.total_drag hz hb L hL D 0 h a b hl.le hd.le] at hp
  refine ⟨hb',zero_change hz hb L hL D C h a b hl.le hd.le,by rw [h1]; exact hp.1,by rw [h2]; exact hp.2,?_⟩
  have hh' : B.net (CompareFV.increment y N) = P.sum := (FiveTerms.compare hb' ht.le trial).1
  rw [hh',FiveTerms.Split.sum,h1,h2]

end Kasumi.WaveBudget
#print axioms Kasumi.WaveBudget.drag_eq
#print axioms Kasumi.WaveBudget.zero_change
#print axioms Kasumi.WaveBudget.shock_eq
#print axioms Kasumi.WaveBudget.measured
