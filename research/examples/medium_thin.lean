import medium_probe_range

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] (S : System H) (B : Feedback S.L S.b)

def accepts (q v : H) (M : ℝ) :=
  {u : H | ∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x}

def responseBall (L : Kernel H) (b : Body) (C : ℝ) :=
  {z : H | ∃ a : H, gram L b a = z ∧ ‖a‖ ≤ C}

theorem response_closed (L : Kernel H) (b : Body) (hv : Visible L b) {C : ℝ} (hc : 0 ≤ C) :
    IsClosed (responseBall L b C) := by
  have he : responseBall L b C = ⋂ w : H, {z | |⟪z,w⟫| ≤ C * ‖gram L b w‖} := by
    ext z
    rw [mem_iInter]
    exact (dominated_load _ _ hv z hc).symm
  rw [he]
  exact isClosed_iInter fun w =>
    isClosed_le (continuous_id.inner continuous_const).abs continuous_const

include B
variable (hf : ¬ FiniteDimensional ℝ H) (q v : H) {M : ℝ}
include hf

theorem response_thin {C : ℝ} (hc : 0 ≤ C) :
    IsNowhereDense (responseBall S.L S.b C) := by
  rw [(response_closed S.L S.b B.visible hc).isNowhereDense_iff,Set.eq_empty_iff_forall_not_mem]
  intro z hz
  obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  apply hf
  refine ((launch_ball_iff (weighted S) (feedback_valid S B 0) 0
    (show (1:ℝ) < 2 by norm_num) z hε).mp ?_).1
  intro u h
  obtain ⟨a,ha,_⟩ := interior_subset (hu h)
  exact (pulse_range S B 0 0 u (show (1:ℝ) < 2 by norm_num)).mpr ⟨a,ha⟩

theorem pulse_category (hM : 1 < M) :
    Dense (accepts S q v M) ∧ IsMeagre (accepts S q v M) := by
  have he : accepts S q v M = Set.range (gram S.L S.b) :=
    Set.ext (fun u => pulse_range S B q v u hM)
  rw [he]
  refine ⟨gram_dense _ _ B.visible,isMeagre_iff_countable_union_isNowhereDense.mpr ?_⟩
  let F := fun n : ℕ => responseBall S.L S.b (n:ℝ)
  refine ⟨Set.range F,?_,countable_range _,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact response_thin S B hf (Nat.cast_nonneg n)
  · rintro _ ⟨a,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_ge ‖a‖
    exact mem_sUnion.mpr ⟨F n,mem_range_self n,⟨a,rfl,hn⟩⟩

/-- Every open ball contains an admissible pulse whose mass preimage
exceeds any proposed bound, even though that pulse has a global solution. -/
theorem pulse_unbounded (hM : 1 < M) (z : H) {ε C : ℝ} (he : 0 < ε) (hc : 0 ≤ C) :
    ∃ d : H, gram S.L S.b d ∈ Metric.ball z ε ∧ C < ‖d‖ ∧
      ∃ x, ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion (launched (weighted S) M v (gram S.L S.b d)) q v t x := by
  let K := responseBall S.L S.b C
  have hk : IsClosed K := response_closed _ _ B.visible hc
  have hi : interior K = ∅ := hk.isNowhereDense_iff.mp (response_thin S B hf hc)
  have hu : (Metric.ball z ε ∩ Kᶜ).Nonempty := by
    by_contra hn
    have hs : Metric.ball z ε ⊆ K := fun x hx => by
      by_contra h
      exact hn ⟨x,hx,h⟩
    have hz := interior_maximal hs Metric.isOpen_ball (Metric.mem_ball_self he)
    rw [hi] at hz
    exact hz
  obtain ⟨u,⟨hb,hn⟩,ha⟩ := (pulse_category S B hf q v hM).1.inter_open_nonempty _
    (Metric.isOpen_ball.inter hk.isOpen_compl) hu
  obtain ⟨d,rfl⟩ := (pulse_range S B q v u hM).mp ha
  exact ⟨d,hb,lt_of_not_ge (fun h => hn ⟨d,rfl,h⟩),pulse_global S B q v d M⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.response_closed
#print axioms Kasumi.FreeBoundary.Medium.response_thin
#print axioms Kasumi.FreeBoundary.Medium.pulse_category
#print axioms Kasumi.FreeBoundary.Medium.pulse_unbounded
