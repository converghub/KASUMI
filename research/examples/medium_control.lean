import medium_energy
import medium_bounded
import medium_extend

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def budget (S : System H) (q v : H) (T : ℝ) :=
  energy S (start q v) + T * S.inlet.cap

def speed (S : System H) (q v : H) (T : ℝ) :=
  Real.sqrt (2 * budget S q v T / S.inertia.c)

variable [CompleteSpace H] {S : System H} {q v : H} {T b t : ℝ} {x : ℝ → State H}

theorem control (hx : Weak S q v b x) (ht : t ∈ Icc 0 b) (hT : b ≤ T) :
    ‖(x t).2.1‖ ≤ speed S q v T ∧ heat (x t).2.2 ≤ budget S q v T := by
  obtain ⟨hl,hs,hr⟩ := losses hx ht
  have hh : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hs
  have hp := stored_nonneg S.L S.b (hx.2 t ht).1
  have hk := positive_form S.inertia (x t).2.1
  have hw := (work_ceiling hx ht).trans (mul_le_mul_of_nonneg_right
    (ht.2.trans hT) S.inlet.cap_nonneg)
  have h := conserved hx ht
  unfold invariant energy at h
  unfold speed budget energy
  constructor
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ S.inertia.pos).mpr
    rw [mul_comm _ S.inertia.c]
    linarith only [hp,hk,hh,hr,hw,h]
  · linarith only [hp,hk,hr,hw,h,mul_nonneg S.inertia.pos.le (sq_nonneg ‖(x t).2.1‖)]

theorem reach (hx : Weak S q v b x) (ht : t ∈ Icc 0 b) (hT : b ≤ T) :
    (x t).1 ∈ Metric.closedBall q (speed S q v T * T) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=b)
    (f:=fun s => (x s).1) (f':=fun s => (x s).2.1)
    (fun _ hu => (hx.2 _ hu).2.1.hasDerivWithinAt)
    (fun _ hu => (control hx (Ico_subset_Icc_self hu) hT).1) t ht
  rw [Metric.mem_closedBall,dist_eq_norm]
  have hh : ‖(x t).1 - q‖ ≤ speed S q v T * t := by simpa only [hx.1,start,sub_zero] using h
  exact hh.trans (mul_le_mul_of_nonneg_left (ht.2.trans hT) (Real.sqrt_nonneg _))

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem bounded_left {g : ℝ → H} {a : H} (hb : 0 < b) (hc : ContinuousOn g (Ico 0 b))
    (hg : Tendsto g (𝓝[<] b) (𝓝 a)) : ∃ C, ∀ s ∈ Ico 0 b, ‖g s‖ ≤ C := by
  obtain ⟨l,hl,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hg.norm (Iio_mem_nhds (show ‖a‖ < ‖a‖+1 by linarith)))
  have hm := max_lt hb (show l < b from hl)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc 0 (max 0 l) ⊆ Ico 0 b from fun _ hz => ⟨hz.1,hz.2.trans_lt hm⟩))
  refine ⟨max M (‖a‖+1), fun s hs => ?_⟩
  rcases le_or_gt s (max 0 l) with he|he
  · exact (hM s ⟨hs.1,he⟩).trans (le_max_left ..)
  · exact (show ‖g s‖ < ‖a‖+1 from h ⟨(le_max_right ..).trans_lt he,hs.2⟩).le.trans
      (le_max_right ..)

/-- Continuation requires a good limiting placement alone. There is no
compact-ball argument in the velocity space. -/
theorem continue_placement (S : System H) (hq : q ∈ Good S.L S.b.region) (v : H)
    (hT : 0 ≤ T)
    (hc : ∀ b ∈ Ioc 0 T, ∀ x : ℝ → State H, (∀ s ∈ Ico 0 b, Weak S q v s x) →
      ∀ a : H, Tendsto (fun s => (x s).1) (𝓝[<] b) (𝓝 a) → a ∈ Good S.L S.b.region) :
    ∃ x, Weak S q v T x := by
  simp_rw [weak_iff]
  refine continue_path (x₀:=start q v) hT (open_valid S) (field_lip S) hq ?_
  intro b hb x hi hd
  have hx : ∀ s ∈ Ico 0 b, Weak S q v s x := fun _ hs =>
    weak_iff.mpr ⟨hi,fun _ hu => hd _ ⟨hu.1,hu.2.trans_lt hs.2⟩⟩
  have hbound := fun s (hs : s ∈ Ico 0 b) =>
    control (hx _ hs) (right_mem_Icc.mpr hs.1) (hs.2.le.trans hb.2)
  obtain ⟨a,ha⟩ := deriv_limit (y:=fun s => (x s).1) (d:=fun s => (x s).2.1)
    hb.1 (fun s hs => ⟨first_rate (hd s hs).2,(hbound s hs).1⟩)
  have hg := hc b hb x hx a ha
  have hl : Tendsto (fun s => stress S.L S.b (x s).1) (𝓝[<] b) (𝓝 (stress S.L S.b a)) :=
    (stress_lip S.L S.b hg).at_continuous.tendsto.comp ha
  have ht : ContinuousOn (fun s => stress S.L S.b (x s).1) (Ico 0 b) := by
    intro s hs
    have hn : (x s).1 ∈ Good S.L S.b.region := (hd s hs).1
    exact ((stress_lip S.L S.b hn).at_continuous.comp
      (f:=fun t => (x t).1) (first_rate (hd s hs).2).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := bounded_left hb.1 ht hl
  obtain ⟨C,hC⟩ := ports_bounded S (max (speed S q v T) (budget S q v T))
  have hf (s) (hs : s ∈ Ico 0 b) :
      ‖field S (x s)‖ ≤ max (speed S q v T) (max ((C+M)/S.inertia.c) C) := by
    obtain ⟨hv,hh⟩ := hbound s hs
    obtain ⟨hw,hz⟩ := hC _ _ (hv.trans (le_max_left ..)) (hh.trans (le_max_right ..))
    have hacc : ‖acceleration S (x s)‖ ≤ (C+M)/S.inertia.c :=
      (solve_bound S.inertia _).trans (div_le_div_of_nonneg_right
        ((norm_sub_le ..).trans (add_le_add hw (hM s hs))) S.inertia.pos.le)
    rw [field,Prod.norm_def,Prod.norm_def]
    exact max_le_max hv (max_le_max hacc hz)
  obtain ⟨z,hz⟩ := deriv_limit (y:=x) (d:=fun s => field S (x s))
    hb.1 (fun s hs => ⟨(hd s hs).2,hf s hs⟩)
  have he : z.1 = a := tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hz) ha
  exact ⟨z,show z.1 ∈ Good S.L S.b.region by rwa [he],hz⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.control
#print axioms Kasumi.FreeBoundary.Medium.reach
#print axioms Kasumi.FreeBoundary.Medium.bounded_left
#print axioms Kasumi.FreeBoundary.Medium.continue_placement
