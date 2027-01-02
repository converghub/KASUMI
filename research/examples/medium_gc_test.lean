import medium_gc_global

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {S : System H} {q v : H} {T : ℝ}

/-- An unweighted bound on a cofinal family. Neither a limiting trajectory
nor compactness of an ambient ball is part of the test. -/
def BoundedFamily (S : System H) (q v : H) (T : ℝ) : Prop :=
  ∃ M : ℝ, ∀ ρ > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) ρ, ∃ x, Motion (bulk S) r q v T x ∧
    ∀ t ∈ Icc 0 T, guard S.L S.b (x t).1 ≤ M

theorem bounded_prefix {M : ℝ} {F : H → ℝ}
    (hF : ∀ a ∈ Good S.L S.b.region, ContinuousAt F a)
    (hb : ∀ ρ > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) ρ, ∃ x, Motion (bulk S) r q v T x ∧
      ∀ t ∈ Icc 0 T, F (x t).1 ≤ M)
    {t : ℝ} {x : ℝ → State H} (ht : t ∈ Icc 0 T) (hx : Weak S q v t x) :
    F (x t).1 ≤ M := by
  obtain ⟨C,hC,d,hd,hclose⟩ := remove_guard (bulk S) ht.1 hx
  by_contra! h
  have he := right_mem_Icc.mpr ht.1
  have hc : ContinuousAt (fun z : State H => F z.1) (x t) :=
    (hF _ (hx.2 t he).1).comp continuousAt_fst
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp (hc (Ioi_mem_nhds h))
  obtain ⟨r,⟨hr,hr'⟩,y,hy,hb'⟩ := hb (min d (δ/(2*C))) (lt_min hd (by positivity))
  obtain ⟨z,hz,he'⟩ := hclose r hr (hr'.trans (min_le_left ..))
  have hy' : Motion (bulk S) r q v t y :=
    ⟨hy.1,fun _ hn => hy.2 _ ⟨hn.1, hn.2.trans ht.2⟩⟩
  have hc' := (le_div_iff₀ (by positivity : 0<2*C)).mp (hr'.trans (min_le_right ..))
  have hm : dist (y t) (x t) < δ := by
    rw [motion_unique hy' hz he]
    exact (he' t he).trans_lt (by linarith)
  exact not_lt_of_ge (hb' t ht) (show M < F (y t).1 from
    hU (Metric.mem_ball.mpr hm))

theorem original_iff (safe : Protected S.L S.b) (hq : q ∈ Good S.L S.b.region) (hT : 0 ≤ T) :
    (∃ x, Weak S q v T x) ↔ BoundedFamily S q v T := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨M,d,hd,hm⟩ := bounded_value (bulk S) hT hy
    refine ⟨M,fun ρ hρ => ?_⟩
    have hr := lt_min hd hρ
    obtain ⟨x,hx⟩ := guarded_path (S:=S) safe hr hq v
    exact ⟨_,⟨hr,min_le_right ..⟩,x,hx T hT,hm _ hr (min_le_left ..) x (hx T hT)⟩
  · rintro ⟨M,hm⟩
    refine continue_placement S hq v hT ?_
    intro b hb x hx a ha
    refine good_limit safe (E:=M) ha ?_ ?_
    · filter_upwards [Ico_mem_nhdsLT hb.1] with t ht
      exact ((hx t ht).2 t (right_mem_Icc.mpr ht.1)).1
    · filter_upwards [Ico_mem_nhdsLT hb.1] with t ht
      exact bounded_prefix (F:=guard S.L S.b)
        (fun _ h => (guard_lip _ _ h).at_continuous) hm ⟨ht.1,ht.2.le.trans hb.2⟩ (hx t ht)

theorem divergent_iff (safe : Protected S.L S.b) (hq : q ∈ Good S.L S.b.region) (hT : 0 ≤ T) :
    (¬ ∃ x, Weak S q v T x) ↔
      ∀ M : ℝ, ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ, ∀ x, Motion (bulk S) r q v T x →
        ∃ t ∈ Icc 0 T, M < guard S.L S.b (x t).1 := by
  rw [original_iff safe hq hT,BoundedFamily]
  push_neg
  rfl

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.bounded_prefix
#print axioms Kasumi.FreeBoundary.Medium.Global.original_iff
#print axioms Kasumi.FreeBoundary.Medium.Global.divergent_iff
