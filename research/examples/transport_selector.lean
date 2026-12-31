import smooth_wait
import transport_limit

/-! A smooth delay below continuous terminal data. Values outside
the material label set need not have any regularity. -/
noncomputable section
namespace Kasumi.TransportSelector
open Coupled Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Near a zero delay the constant zero is feasible. Elsewhere
a constant strictly inside the tolerance interval works. -/
theorem local_choice {S : Set E} {θ e : E → ℝ} {x : E} (hx : x ∈ S)
    (hc : ContinuousOn θ S) (hn : ∀ y ∈ S, 0 ≤ θ y)
    (hu : ContinuousOn e S) (he : ∀ y ∈ S, 0 < e y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ y in 𝓝[S] x, c ≤ θ y ∧ θ y - e y < c := by
  have hd := (hc.sub hu x hx).tendsto
  rcases lt_or_ge (θ x) (e x) with h|h
  · refine ⟨0,le_rfl,?_⟩
    filter_upwards [self_mem_nhdsWithin,hd.eventually_lt_const (sub_neg.mpr h)]
      with y hy h₀ using ⟨hn y hy,h₀⟩
  have hp := he x hx
  let c := θ x - e x / 2
  have lo : θ x - e x < c := by unfold c; linarith
  have hi : c < θ x := sub_lt_self _ (half_pos hp)
  refine ⟨c,(sub_nonneg.mpr h).trans lo.le,?_⟩
  filter_upwards [(hc x hx).tendsto.eventually_const_lt hi,hd.eventually_lt_const lo]
    with y hy h₀ using ⟨hy.le,h₀⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Approximate on a closed set with no uniform lower bound on the
positive tolerance. The returned delay is smooth and nonnegative
on the whole label space, and preserves every prescribed zero. -/
theorem selectOn {S : Set E} (hs : IsClosed S) {θ e : E → ℝ}
    (hc : ContinuousOn θ S) (hn : ∀ y ∈ S, 0 ≤ θ y)
    (hu : ContinuousOn e S) (he : ∀ y ∈ S, 0 < e y) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y) ∧
      ∀ y ∈ S, η y ≤ θ y ∧ θ y < η y + e y := by
  classical
  let A := fun y => if y ∈ S then Icc 0 (θ y) ∩ Ioi (θ y - e y) else Ici 0
  have convex (y) : Convex ℝ (A y) := by
    unfold A
    split
    · exact (convex_Icc _ _).inter (convex_Ioi _)
    exact convex_Ici _
  have locally (x : E) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ A y := by
    by_cases h : x ∈ S
    · obtain ⟨c,hn₀,hh⟩ := local_choice h hc hn hu he
      refine ⟨c,?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp hh] with y hy
      by_cases h₀ : y ∈ S
      · rw [show A y = _ from if_pos h₀]
        exact ⟨⟨hn₀,(hy h₀).1⟩,(hy h₀).2⟩
      rw [show A y = _ from if_neg h₀]
      exact hn₀
    refine ⟨0,?_⟩
    filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy
    rw [show A y = _ from if_neg hy]
    exact le_refl (0:ℝ)
  obtain ⟨η,hη⟩ := exists_smooth_forall_mem_convex_of_local_const 𝓘(ℝ,E) convex locally
  refine ⟨η,contMDiff_iff_contDiff.mp η.contMDiff,?_,?_⟩
  · intro y
    have a := hη y
    unfold A at a
    split at a
    · exact a.1.1
    exact a
  intro y hy
  have a := hη y
  rw [show A y = _ from if_pos hy] at a
  exact ⟨a.1.2,sub_lt_iff_lt_add.mp a.2⟩

theorem selectVariable {θ e : E → ℝ} (hc : Continuous θ) (hn : ∀ y, 0 ≤ θ y)
    (hu : Continuous e) (he : ∀ y, 0 < e y) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y) ∧
      (∀ y, η y ≤ θ y) ∧ ∀ y, θ y < η y + e y := by
  obtain ⟨η,hη,hp,hr⟩ := selectOn isClosed_univ hc.continuousOn
    (fun y _ => hn y) hu.continuousOn (fun y _ => he y)
  exact ⟨η,hη,hp,fun y => (hr y trivial).1,fun y => (hr y trivial).2⟩

theorem selectBelow {θ : Vec → ℝ} (hc : Continuous θ)
    (hh : ∀ y, θ y ∈ Icc (0:ℝ) (1/4)) {e : ℝ} (he : 0 < e) :
    ∃ η : Vec → ℝ, ContDiff ℝ 1 η ∧ (∀ y, 0 ≤ η y) ∧
      (∀ y, η y ≤ θ y) ∧ ∀ y, θ y ≤ η y + e := by
  obtain ⟨η,hη,hp,hl,hu⟩ := selectVariable hc (fun y => (hh y).1) continuous_const (fun _ => he)
  have h₁ : ContDiff ℝ 1 η := by simpa using contDiff_infty.mp hη 1
  exact ⟨η,h₁,hp,hl,fun y => (hu y).le⟩

theorem shift_cost {s θ η e : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) (hl : η ≤ θ) (hu : θ ≤ η+e) :
    Evolve.start (s-η) - Evolve.start (s-θ) ≤ 2*s*e := by
  let u := max (s-η) 0
  let w := max (s-θ) 0
  have hm : w ≤ u := max_le_max (sub_le_sub_left hl _) le_rfl
  have ub : u ≤ s := max_le (sub_le_self _ hη) hs
  have hd : u - w ≤ e := by
    have hn : 0 ≤ w := le_max_right _ _
    have hv : s-θ ≤ w := le_max_left _ _
    exact sub_le_iff_le_add'.mpr (max_le (by linarith only [hu,hv]) (by linarith only [hl,hu,hn]))
  have h := mul_le_mul (show u+w ≤ 2*s by linarith only [hm,ub])
    hd (sub_nonneg.mpr hm) (mul_nonneg zero_le_two hs)
  rw [← sq_sub_sq] at h
  exact h

end Kasumi.TransportSelector
end

#print axioms Kasumi.TransportSelector.local_choice
#print axioms Kasumi.TransportSelector.selectOn
#print axioms Kasumi.TransportSelector.selectVariable
#print axioms Kasumi.TransportSelector.selectBelow
#print axioms Kasumi.TransportSelector.shift_cost
