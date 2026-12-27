import SimplexGoalEstimate
import SimplexLoad
import SimplexEstimate

/-! A goal-oriented error bound for a frozen weak force component.
All cell fields and local lifting coefficients are held fixed. The
two approximate graph potentials can use the same matrix and routes. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t D : Occurrence C I → ℝ} {p : C → ℝ}

theorem repair_dual (g : Grounded π W) (L : Occurrence C I → ℝ) (y : C → ℝ)
    {v : C → Occurrence C I → ℝ} (hv : ∀ i, Route π W i (v i)) :
    Feasible π W 0 (repair (projected π W (dualRaw π W L) y) v) := by
  have h := repaired_pressure g (dual_signed g L) y hv
  refine ⟨h.1,h.2.1,fun z hz => ?_⟩
  rw [h.2.2 z hz,dualRaw,hz,zero_mul,Pi.zero_apply]

variable {α : Type} [Fintype α] {n m : ℕ} {G : Grid C I}
  {V : Volume I n} {R : Rule I m} {s : Solution C I}

structure Sensor (C I α : Type) where
  boundary : C → Finset (Side I)
  shape : C → α → Slot I
  test : C → α → ℝ
  state : C → α → ℝ

def sensed (M : Sensor C I α) (z : Occurrence C I) :=
  forceLoad (M.shape z.1) (M.test z.1) (M.state z.1) z.2

def frozen (G : Grid C I) (V : Volume I n) (R : Rule I m) (M : Sensor C I α)
    (w : Occurrence C I → ℝ) (c : C → Coeff I) :=
  ∑ i, reaction V R (M.boundary i) (referenceFlow G R w c i)
    (trial (M.shape i) (M.test i)) (trial (M.shape i) (M.state i))

def Supported (G : Grid C I) (R : Rule I m) (M : Sensor C I α) (w : Occurrence C I → ℝ) :=
  ∀ i, ∀ f ∈ M.boundary i, (G.mobility (i,f) = 0 ∧ w (i,f) = rawRates G R (i,f)) ∨
    ∀ x, Inside x → OnFace f x →
      trial (M.shape i) (M.test i) x * trial (M.shape i) (M.state i) x = 0

variable {M : Sensor C I α} {P w : Occurrence C I → ℝ}

omit [DecidableEq C] in
theorem sensor_response (V : Volume I n) (hn : 4 ≤ n)
    (hp : Feasible G.mate G.mobility (rawRates G R) P) (hw : Supported G R M w)
    (c : C → Coeff I) :
    frozen G V R M P c - frozen G V R M w c = readout (sensed M) (P-w) := by
  rw [frozen,frozen,← sum_sub_distrib,readout,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro i _
  have hb : FixedBoundary (M.boundary i) (trial (M.shape i) (M.test i))
      (trial (M.shape i) (M.state i)) (changes G R P i) (changes G R w i) := by
    intro f hf x hx hg
    rcases hw i f hf with h|h
    · simp [changes,increment,localRates,h.2,hp.2.2 _ h.1]
    · rw [h x hx hg,mul_zero]
  rw [referenceFlow,referenceFlow,frozen_force V hn R _ _ _ _ _ _ _ _ hb]
  refine sum_congr rfl ?_
  intro f _
  simp only [sensed,changes,increment,localRates,Pi.sub_apply,sub_sub_sub_cancel_right,mul_comm]

theorem force_certificate (hg : Valid G) (hs : Solved G V R s) (hn : 4 ≤ n)
    (hw : Supported G R M w) (c : C → Coeff I)
    (ht : Feasible G.mate G.mobility (rawRates G R) t)
    (hD : Feasible G.mate G.mobility 0 D) (q y : C → ℝ)
    {b : ℝ} (hb : GoalCertificate G.mate G.mobility (rawRates G R) t (sensed M) D q y b) :
    let A := projected G.mate G.mobility (dualRaw G.mate G.mobility (sensed M)) y
    let center := goalCenter G.mate G.mobility (sensed M) t (graphRates G R q) A D w
    |frozen G V R M (graphRates G R s.1) c - frozen G V R M w c - center| ≤ b/2 := by
  dsimp only
  rw [sensor_response V hn hs.feasible hw c]
  exact goal_estimate hg.graph (signed_from_solution hg hs) hs.feasible.2.1 ht hD _ _ _ _ hb

end Kasumi.Simplex

#print axioms Kasumi.Simplex.repair_dual
#print axioms Kasumi.Simplex.sensor_response
#print axioms Kasumi.Simplex.force_certificate
