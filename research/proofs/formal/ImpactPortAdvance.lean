import ImpactPortCell

/-! Continuous solution and implicit update for a prescribed differentiable cumulative drain. An inaccurate momentum step is allowed to have a nonzero work residual. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def curve (L : ℝ → ℝ) (u B t : ℝ) := state u B (decay u 0 t) (L t)

theorem dynamics (u B : ℝ) (hd : HasDerivAt L (R x) x) :
    OpenFV.At (curve L u B) Relax.flux (port (R x)) x := by
  refine ⟨fun _ _ => zero_lt_one,fun e => Empty.elim e,Relax.resistance,Relax.exchange,
    fun c i => ?_,fun c i j => ?_,fun c i => ?_⟩
  · rw [no_mass]
    exact hasDerivAt_const _ _
  · exact (Relax.dynamics u 0 x).momentum c i j
  rw [curve,exchange]
  simpa only [neg_div] using (((hd.const_sub (B+u^2)).div_const 2).const_add 1)

theorem semidiscrete (hu : 0 < u) (hc : Continuous R)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt L (R t) t)
    (hl : ∀ t ∈ Icc 0 T, L t ≤ B) :
    Semi gas (operator R) (curve L u B) 0 T := by
  refine ⟨fun t ht => physical (hl t ht) (Relax.decay_bound hu ht.1),
    fun t ht => dynamics u B (hd t ht),?_⟩
  simp only [curve,source_eq]
  apply Continuous.intervalIntegrable
  unfold decay
  fun_prop

theorem advance (u B a b : ℝ) (hr : residual h x y = 0) :
    OpenFV.Exact (state u B x a) (state u B y (a+h*b)) Relax.flux (port b) h := by
  refine ⟨fun c i => ?_,fun c i j => ?_,fun c i => ?_⟩
  · simp [OpenFV.massResidual,no_mass,state]
  · rw [OpenFV.momentumResidual,momentum]
    change 1*(orient i*y) - 1*(orient i*x) - h * -(orient i*y) = 0
    unfold Relax.residual at hr
    linear_combination orient i * hr
  rw [OpenFV.energyResidual,exchange]
  simp only [state]
  ring

theorem unresolved (h u B a b x y : ℝ) :
    OpenFV.residualWork (state u B x a) (state u B y (a+h*b)) Relax.flux (port b) h =
    -2*y*residual h x y := by
  simp only [OpenFV.residualWork,OpenFV.energyResidual,OpenFV.massResidual,
    OpenFV.momentumResidual,no_mass,exchange,momentum,PhaseAffine.dot]
  simp [state,orient,Fintype.sum_bool,Relax.residual]
  ring

def accumulated (R : ℝ → ℝ) (h : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, h * R (grid 0 h (i+1))

def track (R : ℝ → ℝ) (h u B : ℝ) (w : ℕ → ℝ) (n : ℕ) :=
  state u B (w n) (accumulated R h n)

theorem paid (R : ℝ → ℝ) (h : ℝ) (i : ℕ) :
    accumulated R h (i+1) = accumulated R h i + h * R (grid 0 h (i+1)) :=
  Finset.sum_range_succ _ _

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.dynamics
#print axioms Kasumi.Impact.Port.semidiscrete
#print axioms Kasumi.Impact.Port.advance
#print axioms Kasumi.Impact.Port.unresolved
#print axioms Kasumi.Impact.Port.paid
