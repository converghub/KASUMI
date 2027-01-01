import echo_power

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


open scoped NNReal
open Kasumi.Antiplane

/-- The unknown history is the reservoir after mechanical work.
Only its restriction to the unit time slab is part of the state. -/
structure Run (d : Program) (b β : ℝ) (g : Profile) (w : History) (u : Flow) : Prop where
  rays : Response b β (input d w) g u
  closed : ∀ s : slab, w s = heatIn (input d w) g u s

variable {d : Program} {b β : ℝ} {g : Profile} {w z : History} {u v : Flow}

def shearRun (d : Program) (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (w : History) : Flow :=
  safe (Classical.choose (block_exists hβ hb (input_cont d w) hg).exists)

theorem shear_solves (d : Program) (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (w : History) : Response b β (input d w) g (shearRun d hb hβ hg w) :=
  fixed_solves hb hβ (input_cont d w) hg
    (Classical.choose_spec (block_exists hβ hb (input_cont d w) hg).exists)

def feedback (d : Program) (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (w : History) : History :=
  ⟨fun t => heatIn (input d w) g (shearRun d hb hβ hg w) t,
    (((input_cont d w).add continuous_const).sub
      (energy_continuous (safe_cont _))).comp continuous_subtype_val⟩

theorem feedback_contracts (d : Program) (hb : b ∈ slab) (hβ : β ∈ slab)
    (hg : Initial b g) : ContractingWith (7/32) (feedback d hb hβ hg) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,LipschitzWith.of_dist_le_mul (fun w z => ?_)⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [Real.dist_eq]
  have he := (response_input hb hβ hg (shear_solves d hb hβ hg w)
    (shear_solves d hb hβ hg z) (fun s hs => input_error d w z hs)).2 t t.property
  exact he.trans (by push_cast; linarith)

theorem run_exists (d : Program) (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g) :
    ∃ w u, Run d b β g w u := by
  let w := (feedback_contracts d hb hβ hg).fixedPoint
  have hw : feedback d hb hβ hg w = w := (feedback_contracts d hb hβ hg).fixedPoint_isFixedPt
  exact ⟨w,shearRun d hb hβ hg w,shear_solves d hb hβ hg w,
    fun t => congrArg (fun p : History => p t) hw.symm⟩

theorem run_unique (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Run d b β g w u) (k : Run d b β g z v) : w = z ∧ Coincide u v := by
  have he := (response_input hb hβ hg h.rays k.rays
    (fun s hs => input_error d w z hs)).2
  have hh : dist w z ≤ 7*(dist w z/8)/4 := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    rw [Real.dist_eq,h.closed t,k.closed t]
    exact he t t.property
  have hz : w = z := dist_le_zero.mp (by linarith only [hh])
  subst z
  exact ⟨rfl,response_unique hb hβ hg h.rays k.rays⟩

end Kasumi.Echo
end
#print axioms Kasumi.Echo.shear_solves
#print axioms Kasumi.Echo.feedback_contracts
#print axioms Kasumi.Echo.run_exists
#print axioms Kasumi.Echo.run_unique
