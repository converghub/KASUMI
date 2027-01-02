import medium_gc_test

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Metric
variable [CompleteSpace H] {S : System H} {q v : H} {T : ℝ} {y : ℝ → State H}

theorem uniform_margin (hT : 0 ≤ T) (hy : Weak S q v T y) :
    ∃ δ > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ, ∀ x, Motion (bulk S) r q v T x →
      ∀ t ∈ Icc 0 T, ∀ p ∈ S.b.region, δ ≤ vol S.L (x t).1 p := by
  let k := fun t => ((0:ℝ), (y t).1)
  have hk : ContinuousOn k (Icc 0 T) := fun t ht =>
    continuousWithinAt_const.prodMk ((hy.2 t ht).2.1.continuousAt.continuousWithinAt)
  let A := k '' Icc 0 T
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn hk
  let G := fun z : ℝ × H => fun p => vol S.L z.2 p - z.1
  have hg : Continuous (Function.uncurry G) :=
    ((smooth_vol S.L).continuous.comp (continuous_fst.snd.prodMk continuous_snd)).sub
      continuous_fst.fst
  have hu : A ⊆ {z | ∀ p ∈ S.b.region, 0 < G z p} := by
    rintro _ ⟨t,ht,rfl⟩ p hp
    exact sub_pos.mpr ((hy.2 t ht).1 p hp)
  obtain ⟨δ,hδ,hU⟩ := hA.exists_cthickening_subset_open (all_open hg S.b.compact) hu
  obtain ⟨C,hC,d,hd,hl⟩ := remove_guard (bulk S) hT hy
  refine ⟨δ,hδ,min d (δ/C),lt_min hd (div_pos hδ hC),fun r hr x hx t ht p hp => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr.2
  obtain ⟨z,hz,he⟩ := hl r hr.1 hr₁
  rw [motion_unique hx hz ht]
  have hb : (δ,(z t).1) ∈ closedBall (k t) δ := by
    rw [mem_closedBall, Prod.dist_eq,max_le_iff]
    have hq := (he t ht).trans ((le_div_iff₀' hC).mp hr₂)
    rw [Prod.dist_eq,max_le_iff] at hq
    exact ⟨by simp [k, Real.norm_eq_abs, abs_of_pos hδ],hq.1⟩
  exact (sub_pos.mp (hU (closedBall_subset_cthickening (mem_image_of_mem k ht) δ hb) p hp)).le

def Separated (S : System H) (q v : H) (T : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ ρ > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) ρ, ∃ x, Motion (bulk S) r q v T x ∧
    ∀ t ∈ Icc 0 T, ∀ p ∈ S.b.region, δ ≤ vol S.L (x t).1 p

/-- The equivalence does not require any exterior, boundary density,
or global existence hypothesis on the regularized equation. -/
theorem margin_iff (hq : q ∈ Good S.L S.b.region) (hT : 0 ≤ T) :
    (∃ x, Weak S q v T x) ↔ Separated S q v T := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨δ,hδ,ρ,hρ,hm⟩ := uniform_margin hT hy
    obtain ⟨C,_,d,hd,hc⟩ := remove_guard (bulk S) hT hy
    refine ⟨δ,hδ,fun s hs => ?_⟩
    have hr := lt_min hd (lt_min hs hρ)
    obtain ⟨x,hx,_⟩ := hc _ hr (min_le_left ..)
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp (min_le_right d (min s ρ))
    exact ⟨_,⟨hr,h₁⟩,x,hx,hm _ ⟨hr,h₂⟩ x hx⟩
  · rintro ⟨δ,hδ,hm⟩
    refine continue_placement S hq v hT ?_
    intro b hb x hx a ha p hp
    have hc : Continuous (fun z => vol S.L z p) :=
      (smooth_vol S.L).continuous.comp (f:=fun z : H => (z,p)) (continuous_id.prodMk (continuous_const (y:=p)))
    have he : Tendsto (fun t => vol S.L (x t).1 p) (𝓝[<] b) (𝓝 (vol S.L a p)) :=
      (hc.tendsto a).comp ha
    refine hδ.trans_le (ge_of_tendsto he ?_)
    filter_upwards [Ico_mem_nhdsLT hb.1] with t ht
    apply neg_le_neg_iff.mp
    refine bounded_prefix (T:=T) (S:=S) (q:=q) (v:=v) (F:=fun z => -vol S.L z p)
      (fun _ _ => hc.neg.continuousAt) ?_ ⟨ht.1,ht.2.le.trans hb.2⟩ (hx t ht)
    intro ρ hρ
    obtain ⟨r,hr,y,hy,hs⟩ := hm ρ hρ
    exact ⟨r,hr,y,hy,fun u hu => neg_le_neg (hs u hu p hp)⟩

theorem collapse_iff (hq : q ∈ Good S.L S.b.region) (hT : 0 ≤ T) :
    (¬ ∃ x, Weak S q v T x) ↔
      ∀ δ > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ, ∀ x, Motion (bulk S) r q v T x →
        ∃ t ∈ Icc 0 T, ∃ p ∈ S.b.region, vol S.L (x t).1 p < δ := by
  rw [margin_iff hq hT,Separated]
  push_neg
  rfl

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.uniform_margin
#print axioms Kasumi.FreeBoundary.Medium.Global.margin_iff
#print axioms Kasumi.FreeBoundary.Medium.Global.collapse_iff
