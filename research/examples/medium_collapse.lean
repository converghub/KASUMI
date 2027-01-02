import medium_control
import medium_triangular

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A single material point reaches zero determinant at the limiting
placement. The path is required only before the collapse. -/
def Collapse (S : System H) (q v : H) (T : ℝ) :=
  ∃ b ∈ Ioc 0 T, ∃ x : ℝ → State H, (∀ s ∈ Ico 0 b, Weak S q v s x) ∧
    ∃ a : H, Tendsto (fun s => (x s).1) (𝓝[<] b) (𝓝 a) ∧
      ∃ p ∈ S.b.region, vol S.L a p = 0

variable [CompleteSpace H] (S : System H) {q v : H} {T : ℝ}

theorem collapse_iff (hq : q ∈ Good S.L S.b.region) (v : H) (hT : 0 ≤ T) :
    (¬ ∃ x, Weak S q v T x) ↔ Collapse S q v T := by
  constructor
  · intro hn
    by_contra he
    apply hn
    apply continue_placement S hq v hT
    intro b hb x hx a ha p hp
    have hpmap : Continuous (fun r : H => (r,p)) := continuous_id.prodMk continuous_const
    have hf := (smooth_vol S.L).continuous.comp hpmap
    have hc : Tendsto (fun s => vol S.L (x s).1 p) (𝓝[<] b) (𝓝 (vol S.L a p)) :=
      (hf.continuousAt (x:=a)).tendsto.comp ha
    have hv : 0 ≤ vol S.L a p := ge_of_tendsto hc (by
      filter_upwards [Ico_mem_nhdsLT hb.1] with s hs
      exact ((hx s hs).2 _ (right_mem_Icc.mpr hs.1)).1 p hp |>.le)
    exact hv.lt_of_ne (fun h => he ⟨b,hb,x,hx,a,ha,p,hp,h.symm⟩)
  · rintro ⟨b,hb,x,hx,a,ha,p,hp,hp0⟩ ⟨y,hy⟩
    have hh := hy.2 b ⟨hb.1.le,hb.2⟩
    have he : (fun s => (y s).1) =ᶠ[𝓝[<] b] (fun s => (x s).1) := by
      filter_upwards [Ico_mem_nhdsLT hb.1] with s hs
      exact congrArg Prod.fst (unique (restrict_time hy (hs.2.le.trans hb.2)) (hx s hs)
        (right_mem_Icc.mpr hs.1))
    have hz : (y b).1 = a := tendsto_nhds_unique
      ((hh.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he) ha
    exact (hh.1 p hp).ne' (by rw [hz,hp0])

theorem horizon (hq : q ∈ Good S.L S.b.region) (v : H) (hT : 0 ≤ T)
    (hs : Metric.closedBall q (speed S q v T * T) ⊆ Good S.L S.b.region) :
    ∃ x, Weak S q v T x := by
  apply continue_placement S hq v hT
  intro b hb x hx a ha
  apply hs
  refine Metric.isClosed_closedBall.mem_of_tendsto ha ?_
  filter_upwards [Ico_mem_nhdsLT hb.1] with s hu
  exact reach (hx s hu) (right_mem_Icc.mpr hu.1) (hu.2.le.trans hb.2)

theorem triangular_horizon (h : Triangular S.L) (q v : H) (hT : 0 ≤ T) :
    ∃ x, Weak S q v T x := by
  have hall (a : H) : a ∈ Good S.L S.b.region := fun p _ => by
    rw [triangular_volume S.L h a p]
    exact one_pos
  exact horizon S (hall q) v hT (fun a _ => hall a)

theorem assemble_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {U : Set E} {x₀ : E} (hl : ∀ z ∈ U, NearLip f z)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ x, Path f U x₀ t x) :
    ∃ x, ∀ t : ℝ, 0 ≤ t → Path f U x₀ t x := by
  have restrict {t b : ℝ} {u : ℝ → E} (hu : Path f U x₀ b u) (ht : t ≤ b) : Path f U x₀ t u :=
    ⟨hu.1,fun _ hs => hu.2 _ ⟨hs.1,hs.2.trans ht⟩⟩
  choose y hy using fun t : ℝ => h (|t|+1) (by positivity)
  let x := fun t => if 0 ≤ t then y t t else y 0 t
  have hg (b : ℝ) (s : ℝ) (hs : s ∈ Icc 0 (|b|+1)) : x s = y b s := by
    simp only [x,if_pos hs.1]
    exact path_unique hl (restrict (hy s) ((le_abs_self s).trans (le_add_of_nonneg_right one_pos.le)))
      (restrict (hy b) hs.2) (right_mem_Icc.mpr hs.1)
  refine ⟨x, fun t _ => ⟨by simpa [x] using (hy 0).1,fun s hs => ?_⟩⟩
  have hb : s < |s|+1 := (le_abs_self s).trans_lt (lt_add_one _)
  have hd := ((hy s).2 s ⟨hs.1,hb.le⟩)
  rw [hg s s ⟨hs.1,hb.le⟩]
  refine ⟨hd.1,hd.2.congr_of_eventuallyEq ?_⟩
  rcases hs.1.eq_or_lt with he|hp
  · subst s
    filter_upwards [Iio_mem_nhds hb] with u hu
    by_cases hu' : 0 ≤ u
    · exact hg 0 u ⟨hu',le_of_lt hu⟩
    · simp only [x,if_neg hu']
  · filter_upwards [Ioo_mem_nhds hp hb] with u hu
    exact hg s u ⟨hu.1.le,hu.2.le⟩

/-- A single forward trajectory, including an ambient derivative at time zero. -/
theorem global_path (h : Triangular S.L) (q v : H) :
    ∃ x, ∀ t : ℝ, 0 ≤ t → Weak S q v t x := by
  simp_rw [weak_iff]
  exact assemble_path (field_lip S) (fun _ ht => by
    obtain ⟨x,hx⟩ := triangular_horizon S h q v ht
    exact ⟨x,weak_iff.mp hx⟩)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.collapse_iff
#print axioms Kasumi.FreeBoundary.Medium.horizon
#print axioms Kasumi.FreeBoundary.Medium.triangular_horizon
#print axioms Kasumi.FreeBoundary.Medium.assemble_path
#print axioms Kasumi.FreeBoundary.Medium.global_path
