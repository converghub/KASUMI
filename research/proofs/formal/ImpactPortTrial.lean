import ImpactPortAdvance

/-! The same sampled drain drives the converged and stopped solves. The velocity path alone controls the iteration error. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def Ready (R : ℝ → ℝ) (B h : ℝ) (n : ℕ) :=
  ∀ i ≤ n, accumulated R h i ≤ B

theorem path (hb : Ready R B h n) (hw : Admissible u w n) :
    Path gas (operator R) (grid 0 h) (track R h u B w) n :=
  ⟨fun i hi => physical (hb i hi) (hw.2 i hi),fun _ _ e => Empty.elim e,
    fun _ _ => Relax.resistance,fun _ _ => Relax.exchange⟩

theorem complete (R : ℝ → ℝ) (u B : ℝ) (hh : 0 < h) (n : ℕ) :
    Exact (operator R) (grid 0 h) (track R h u B (be u h)) n := by
  intro i _
  simp only [CompareFV.eval,CompareFV.port,track,operator,paid,Relax.step_size]
  exact advance u B _ _ (Relax.be_resolves u hh i)

theorem trial (hu : 0 < u) (hh : 0 < h) (hT : grid 0 h n = T) (hz : L 0 = 0)
    (hs : Semi gas (operator R) (curve L u B) 0 T) (hb : Ready R B h n)
    (hw : Admissible u w n) :
    Trial gas (operator R) (curve L u B) (grid 0 h)
      (track R h u B (be u h)) (track R h u B w) n 0 T := by
  refine ⟨⟨Relax.start_grid 0 h,hT,fun i _ => Relax.increasing 0 hh i⟩,?_,
    hs,path hb (Relax.admissible_be hu hh _),complete R u B hh _,path hb hw⟩
  simp [track,curve,hw.1,Relax.initial_be,Relax.initial_decay,hz,accumulated]

theorem increment_eq (R : ℝ → ℝ) (B h : ℝ) (hw : Admissible u w n) :
    increment (track R h u B w) n = u^2 - (w n)^2 - accumulated R h n := by
  rw [increment,track,track,internal_eq,internal_eq,hw.1]
  simp only [accumulated,Finset.range_zero,Finset.sum_empty]
  ring

theorem defect_eq (R : ℝ → ℝ) (B u h : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    defect (operator R) (grid 0 h) (track R h u B w) n =
      ∑ i ∈ Finset.range n, -2*w (i+1)*residual h (w i) (w (i+1)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CompareFV.eval,CompareFV.port,track,operator,paid,Relax.step_size]
  exact unresolved _ _ _ _ _ _ _

theorem semi_eq (hz : L 0 = 0) (ht : 0 ≤ T)
    (hs : Semi gas (operator R) (curve L u B) 0 T) :
    semivalue (operator R) (curve L u B) 0 T = u^2 - (decay u 0 T)^2 - L T := by
  rw [continuous_time ht hs,curve,curve,internal_eq,internal_eq,Relax.initial_decay,hz]
  ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.path
#print axioms Kasumi.Impact.Port.complete
#print axioms Kasumi.Impact.Port.trial
#print axioms Kasumi.Impact.Port.increment_eq
#print axioms Kasumi.Impact.Port.defect_eq
#print axioms Kasumi.Impact.Port.semi_eq
