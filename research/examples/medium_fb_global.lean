import medium_fb_trap

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {t : ℝ}

variable {u : Phase n} {T : ℝ}

/-- The size bound and the entropy floors hold on every prefix. -/
theorem barrier {L : ℝ} (hu : u.1 = 0) (hi : u ∈ admissible n)
    (hp : ∀ r ∈ Icc 0 T, |1-S.p r| ≤ L) (ht : t ∈ Icc 0 T)
    (hx : Path (flow S) (admissible n) u t x) :
    x t ∈ trap S u T (size S u * Real.exp ((L * speedFactor S)*T)) := by
  have htt := right_mem_Icc.mpr ht.1
  have hL := (abs_nonneg _).trans (hp _ ht)
  have hg := growth S hu hx (fun r hr => hp r ⟨hr.1,hr.2.trans ht.2⟩) htt
  refine trapped S (by rw [clock S hu hx htt]; exact ht) (hx.2 t htt).1
    (hg.trans ?_) (entropy S hx htt)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL (speed_pos S).le))) (size_pos S hi).le

/-- No sign or smallness restriction on the external pressure.
No positive lower bound along a prospective solution is assumed. -/
theorem existence (hu : u.1 = 0) (hi : u ∈ admissible n) (hT : 0 ≤ T) :
    ∃ x, Path (flow S) (admissible n) u T x := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_const.sub S.regular.continuous |>.continuousOn (f := fun t => 1-S.p t))
  simp only [Real.norm_eq_abs] at hL
  let B := size S u * Real.exp ((L * speedFactor S)*T)
  have hB : 0 < B := mul_pos (size_pos S hi) (Real.exp_pos _)
  have hc : IsCompact (trap S u T B) := compact_trap S
  have hs : trap S u T B ⊆ admissible n := trap_safe S hi hB
  have hf : ContinuousOn (flow S) (trap S u T B) :=
    fun _ hz => (smooth S (hs hz)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf
  refine continue_path hT open_domain (fun _ hz => smooth_lip (smooth S hz)) hi ?_
  intro b hb y hy hd
  have he (r) (hr : r ∈ Ico 0 b) : y r ∈ trap S u T B :=
    barrier S hu hi hL ⟨hr.1,hr.2.le.trans hb.2⟩
      ⟨hy,fun s h => hd s ⟨h.1,h.2.trans_lt hr.2⟩⟩
  obtain ⟨w,hw⟩ := deriv_limit (y := y) (d := fun r => flow S (y r)) (C := C)
    hb.1 (fun r hr => ⟨(hd r hr).2,hC _ (he r hr)⟩)
  exact ⟨w,hs (hc.isClosed.mem_of_tendsto hw (mem_of_superset (Ico_mem_nhdsLT hb.1)
    (fun r hr => he r hr))),hw⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.barrier
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.existence
