import EvolveMotion
import Mathlib.Analysis.ODE.PicardLindelof

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Metric Filter EvolveMotion
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The equation holds on a neighborhood of each interior point. We ask
for ambient derivatives even at the two endpoints of the time interval. -/
def Path (f : E → E) (U : Set E) (x₀ : E) (T : ℝ) (x : ℝ → E) :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, x t ∈ U ∧ HasDerivAt x (f (x t)) t

variable {f : E → E} {U : Set E} {x₀ : E} {T t ε δ : ℝ}
    {x y d : ℝ → E} {K : ℝ≥0}

theorem local_path [CompleteSpace E] (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 z, LipschitzOnWith K f S)
    (hi : x₀ ∈ U) : ∃ T > (0:ℝ), ∃ x, Path f U x₀ T x := by
  obtain ⟨L,S,hS,hL⟩ := hl x₀ hi
  have hc : ContinuousAt f x₀ :=
    (hL.continuousOn _ (mem_of_mem_nhds hS)).continuousAt hS
  let C := 1 + ‖f x₀‖
  have hC : 0 < C := by unfold C; positivity
  have hn : {z | ‖f z‖ < C} ∈ 𝓝 x₀ :=
    hc.norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_of_pos_left _ one_pos))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hS hn)
  let a := r/C
  have ha : 0 < a := div_pos hr hC
  have hpl : IsPicardLindelof (fun _ => f) (-a) 0 a x₀ L r C := {
    ht₀ := ⟨neg_nonpos.mpr ha.le,ha.le⟩
    hR := hr.le
    lipschitz := fun _ _ => hL.mono (fun _ hz => (hs hz).1)
    cont := fun _ _ => continuousOn_const
    norm_le := fun _ _ _ hz => le_of_lt (hs hz).2
    C_mul_le_R := by simp only [sub_zero,zero_sub,neg_neg,max_self,a,
      mul_div_cancel₀ _ hC.ne',le_refl] }
  obtain ⟨z,hz,hd⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x₀
  have hd' (s) (hs : s ∈ Ioo (-a) a) : HasDerivAt z (f (z s)) s :=
    (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have h0 : (0:ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have hm := (hd' 0 h0).continuousAt.preimage_mem_nhds (ho.mem_nhds (hz.symm ▸ hi))
  obtain ⟨T,hT,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem hm (isOpen_Ioo.mem_nhds h0)))
  exact ⟨T,hT,z,hz,fun s hs => ⟨(hsub hs).1,hd' s (hsub hs).2⟩⟩

/-- A Lipschitz constant on the whole state space is unnecessary.
Propagate agreement from any attained time along a short right interval. -/
theorem path_unique (hl : ∀ z ∈ U, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 z, LipschitzOnWith K f S)
    (hx : Path f U x₀ T x) (hy : Path f U x₀ T y) : EqOn x y (Icc 0 T) := by
  have cx : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).2.continuousAt.continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy.2 t ht).2.continuousAt.continuousWithinAt
  have hc : IsClosed ({t | x t = y t} ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq cx cy
  refine hc.Icc_subset_of_forall_mem_nhdsWithin (hx.1.trans hy.1.symm) ?_
  rintro t ⟨he,ht⟩
  change x t = y t at he
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨L,S,hS,hL⟩ := hl _ (hx.2 _ ht').1
  have hm := (hx.2 t ht').2.continuousAt.preimage_mem_nhds hS
  have hn := (hy.2 t ht').2.continuousAt.preimage_mem_nhds (he ▸ hS : S ∈ 𝓝 (y t))
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (inter_mem
    (mem_nhdsWithin_of_mem_nhds (inter_mem hm hn)) (Icc_mem_nhdsGE_of_mem ht))
  have hi : Icc t s ⊆ Icc 0 T := fun _ hz => (hsub hz).2
  have hh := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hL) (cx.mono hi)
    (fun _ h => (hx.2 _ (hi (Ico_subset_Icc_self h))).2.hasDerivWithinAt)
    (fun _ h => (hsub (Ico_subset_Icc_self h)).1.1) (cy.mono hi)
    (fun _ h => (hy.2 _ (hi (Ico_subset_Icc_self h))).2.hasDerivWithinAt)
    (fun _ h => (hsub (Ico_subset_Icc_self h)).1.2) he
  exact mem_of_superset (Icc_mem_nhdsGT hs) (fun _ h => hh h)

theorem path_error (hl : LipschitzOnWith K f U)
    (hx : Path f U x₀ T x) (hy : Approx (fun _ => f) 0 T y d ε)
    (hs : ∀ t ∈ Ico 0 T, y t ∈ U) (hi : dist x₀ (y 0) ≤ δ) (ht : t ∈ Icc 0 T) :
    dist (x t) (y t) ≤ gronwallBound δ K ε t := by
  have h : Track (fun _ => f) 0 T x := fun s hs => (hx.2 s hs).2.hasDerivWithinAt
  have a := exact_track h
  simpa only [zero_add,sub_zero] using
    dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => U)
      (fun _ _ => hl) a.cont a.deriv a.residual
      (fun _ h => (hx.2 _ (Ico_subset_Icc_self h)).1) hy.cont hy.deriv hy.residual hs
      (show dist (x 0) (y 0) ≤ δ by rw [hx.1]; exact hi) t ht

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.local_path
#print axioms Kasumi.FreeBoundary.Medium.path_unique
#print axioms Kasumi.FreeBoundary.Medium.path_error
