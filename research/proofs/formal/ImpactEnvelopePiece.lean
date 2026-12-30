import ImpactEnvelopePatch

/-! A globally stable extension with prescribed strict upper tests at finitely many points. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}


variable {ι : Type*} [Finite ι] {x : ι → E} {fns : ι → E → ℝ}

def Separated (x : ι → E) (fns : ι → E → ℝ) :=
  ∀ i j, i ≠ j → tangent (fns i) (x i) (x j) < fns j (x j)

omit [Finite ι] in
theorem distinct (hs : Separated x fns) : Function.Injective x := by
  intro i j he
  by_contra hn
  have h := hs i j hn
  have h' := hs j i (Ne.symm hn)
  simp [tangent, he] at h h'
  exact (not_lt.mpr h'.le) h


theorem choose_small {P : ℝ → Prop} (h : ∀ᶠ a in 𝓝 0, P a) {b : ℝ} (hb : 0 < b) :
    ∃ a, 0 < a ∧ P a ∧ a < b := by
  have H : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  exact (H.and ((h.and (eventually_lt_nhds hb)).filter_mono nhdsWithin_le_nhds)).exists

theorem piece (ho : IsOpen K) (hc : Convex ℝ K)
    (hf : ∀ i, Germ K (fns i) (x i)) (hs : Separated x fns) (i : ι) :
    ∃ U, Good K U ∧ U =ᶠ[𝓝 (x i)] fns i ∧ ∀ j, i ≠ j → U (x j) < fns j (x j) := by
  have H := (hf i).self_of_nhds
  obtain ⟨b, hb, hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds H.gradient)
  have A : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ j, i ≠ j →
      tangent (fns i) (x i) (x j) + a * dist (x j) (x i) < fns j (x j) := by
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have cl : Continuous (fun a : ℝ => tangent (fns i) (x i) (x j) + a * dist (x j) (x i)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    filter_upwards [cl.continuousAt.eventually (gt_mem_nhds
      (by simpa using hs i j h : (fun a : ℝ =>
        tangent (fns i) (x i) (x j) + a * dist (x j) (x i)) 0 < fns j (x j)))] with a ha
    exact fun _ => ha
  obtain ⟨a, ha, hA, hab⟩ := choose_small A hb
  have hball := (Metric.closedBall_subset_closedBall hab.le).trans hk
  obtain ⟨r, hr, hsml⟩ := Metric.eventually_nhds_iff.mp
    ((hf i).and (first_order H (show 0 < a/8 by positivity)))
  have B : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ j, i ≠ j → R < dist (x j) (x i) := by
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (eventually_lt_nhds (dist_pos.mpr ((distinct hs).ne (Ne.symm h)))).mono
      (fun _ hu _ => hu)
  obtain ⟨R, hR, hB, hRr⟩ := choose_small B hr
  exact ⟨patch (fns i) (x i) a R, patch_good hc ha hR hball
    (fun _ ht => hsml (lt_of_le_of_lt ht hRr)), patch_near ha hR H.smooth.continuousAt,
    fun j hj => by
      rw [patch, if_neg (not_le.mpr (hB j hj))]
      exact (cap_away ha hR).trans_lt (hA j hj)⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.distinct
#print axioms Kasumi.Impact.Envelope.choose_small
#print axioms Kasumi.Impact.Envelope.piece
