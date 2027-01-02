import medium_source

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {S : System H} (A : Lift S)

/-- The mass-scaled residual is exact including in modes with very small
mass. A uniform estimate against the unscaled test norm would not suffice. -/
theorem physical_residual {y : State H} (hy : y ∈ valid S) (a : H) {ε : ℝ} (he : 0 ≤ ε) :
    (∀ w : H, |ordinary S.L S.b a w + work S.L S.b y.1 w -
      ⟪applied S y.2.1 y.2.2,w⟫| ≤ ε * ‖gram S.L S.b w‖) ↔
    dist a (A.accel y) ≤ ε := by
  have h (w : H) : ordinary S.L S.b a w + work S.L S.b y.1 w - ⟪applied S y.2.1 y.2.2,w⟫ =
      ⟪gram S.L S.b (a-A.accel y),w⟫ := by
    rw [map_sub,A.source _ hy,inner_sub_left,gram_inner,net,inner_sub_left,
      stress_work S.L S.b hy]
    ring
  simp_rw [h]
  rw [dominated_load _ _ A.visible _ he,dist_eq_norm]
  constructor
  · rintro ⟨u,hu,hn⟩
    rwa [← gram_inj _ _ A.visible hu]
  · exact fun hn => ⟨_,rfl,hn⟩

structure OrdinaryTrial (S : System H) (T : ℝ) (y d : ℝ → State H) (ε : ℝ) : Prop where
  cont : ContinuousOn y (Icc 0 T)
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (d t) (Ici t) t
  placement : ∀ t ∈ Ico 0 T, dist (d t).1 (y t).2.1 ≤ ε
  momentum : ∀ t ∈ Ico 0 T, ∀ w : H,
    |ordinary S.L S.b (d t).2.1 w + work S.L S.b (y t).1 w -
      ⟪applied S (y t).2.1 (y t).2.2,w⟫| ≤ ε * ‖gram S.L S.b w‖
  rates : ∀ t ∈ Ico 0 T, dist (d t).2.2 (changes S (y t).2.1 (y t).2.2) ≤ ε

variable {C T R ε δ : ℝ} {q v : H} {K : ℝ≥0} {y d : ℝ → State H}

theorem ordinary_certified {U : Set (State H)} (hT : 0 ≤ T) (hr : 0 < R)
    (hb : Bound S.L S.b.region C) (hU : U ⊆ valid S)
    (hl : LipschitzOnWith K (drift A) U) (hy : OrdinaryTrial S T y d ε)
    (hs : ∀ t ∈ Icc 0 T, Metric.closedBall (y t) R ⊆ U)
    (hi : dist (start q v) (y 0) ≤ δ) (hε : 0 ≤ ε) (hR : gronwallBound δ K ε T ≤ R) :
    ∃ x, OrdinaryMotion S q v T x ∧ ∀ t ∈ Icc 0 T,
      Enclosed S (x t) (y t) C (gronwallBound δ K ε t) := by
  have he : EvolveMotion.Approx (fun _ => drift A) 0 T y d ε := by
    refine ⟨hy.cont,hy.deriv,fun t ht => ?_⟩
    have hg := hU (hs t (Ico_subset_Icc_self ht) (Metric.mem_closedBall_self hr.le))
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le (hy.placement t ht) (max_le
      ((physical_residual A hg _ hε).mp (hy.momentum t ht)) (hy.rates t ht))
  obtain ⟨x,⟨hx,hd⟩,hdist⟩ := tube_path hT hr hl he hs hi
    (tube_bound (dist_nonneg.trans hi) hε hR)
  exact ⟨x,(ordinary_path_iff A).mpr ⟨hx,fun s h => ⟨hU (hd s h).1,(hd s h).2⟩⟩,
    fun s h => all_labels hb (hdist s h)⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.physical_residual
#print axioms Kasumi.FreeBoundary.Medium.ordinary_certified
