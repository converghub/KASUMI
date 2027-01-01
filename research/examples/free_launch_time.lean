import free_criterion

/-! A finite time and a local-in-time criterion on arbitrary C¹ data.
Injectivity is a global restriction in addition to the local balances. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

variable {v : Vec → Vec} {b : Body} {c T : ℝ}

def Coasting (v : Vec → Vec) (b : Body) (c T : ℝ) : Prop :=
  (coast v).Balance b c T 0 ∧ ∀ t ∈ Icc 0 T, InjOn ((coast v).pos t) b.region

def Separated (v : Vec → Vec) (b : Body) (T : ℝ) : Prop :=
  ∀ x ∈ b.region, ∀ y ∈ b.region, x ≠ y →
    y - x ∉ (fun s : ℝ => s • (v x - v y)) '' Icc 0 T

theorem separated_iff :
    Separated v b T ↔ ∀ t ∈ Icc 0 T, InjOn ((coast v).pos t) b.region := by
  constructor
  · intro h t ht x hx y hy he
    by_contra hn
    apply h x hx y hy hn
    refine ⟨t,ht,?_⟩
    change x + t • v x = y + t • v y at he
    change t • (v x - v y) = y - x
    rw [smul_sub,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using he
  · rintro h x hx y hy hn ⟨s,hs,he⟩
    apply hn
    apply h s hs hx hy
    change s • (v x - v y) = y - x at he
    rw [smul_sub,sub_eq_sub_iff_add_eq_add] at he
    change x + s • v x = y + s • v y
    simpa only [add_comm] using he

theorem coasting_iff (hv : ContDiff ℝ 1 v) (hb : b.region.Nonempty) (hT : 0 < T) :
    Coasting v b c T ↔ 0 < dilation c T ∧ Compatible v b c ∧ Separated v b T := by
  rw [Coasting,coast_iff hv hb hT,separated_iff,and_assoc]

theorem gradient_bound (hv : ContDiff ℝ 1 v) (b : Body) :
    ∃ L : ℝ, ∀ x ∈ b.region, ∀ y ∈ b.region, ‖v x - v y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨r,hr⟩ := b.compact.isBounded.subset_closedBall 0
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Vec) r).exists_bound_of_continuousOn
    (hv.continuous_fderiv le_rfl).continuousOn
  exact ⟨L,fun _ hx _ hy => (convex_closedBall (0:Vec) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hv.differentiable le_rfl x) hL (hr hy) (hr hx)⟩

/-- The bound is on all pairs of labels, including distinct components. -/
theorem separation_bound {L t : ℝ}
    (hL : ∀ x ∈ b.region, ∀ y ∈ b.region, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (ht : 0 ≤ t) {x y : Vec} (hx : x ∈ b.region) (hy : y ∈ b.region) :
    (1 - t * L) * ‖x - y‖ ≤ ‖(coast v).pos t x - (coast v).pos t y‖ := by
  have he : (coast v).pos t x - (coast v).pos t y = (x-y) + t • (v x-v y) := by
    simp only [coast,smul_sub]
    abel
  rw [he]
  have hh := norm_sub_le ((x-y) + t • (v x-v y)) (t • (v x-v y))
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (hL x hx y hy) ht]

theorem local_coasting_iff (hv : ContDiff ℝ 1 v) (hb : b.region.Nonempty) :
    (∃ T : ℝ, 0 < T ∧ Coasting v b c T) ↔ Compatible v b c := by
  constructor
  · rintro ⟨T,hT,h⟩
    exact ((coasting_iff hv hb hT).mp h).2.1
  · intro ha
    obtain ⟨L,hL⟩ := gradient_bound hv b
    obtain ⟨u,hu,hw⟩ := initial_window c
    obtain ⟨r,hr,hv'⟩ := initial_window (-L)
    have ht := lt_min hu hr
    refine ⟨min u r,ht,(coast_iff hv hb ht).mpr
      ⟨hw _ ⟨ht.le,min_le_left _ _⟩,ha⟩,?_⟩
    intro s hs x hx y hy he
    have hm := hv' s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
    have hn : 0 < 1 - s*L := by unfold dilation at hm; linarith
    have hh := separation_bound hL hs.1 hx hy
    rw [he,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hn))

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.separated_iff
#print axioms Kasumi.FreeBoundary.coasting_iff
#print axioms Kasumi.FreeBoundary.gradient_bound
#print axioms Kasumi.FreeBoundary.separation_bound
#print axioms Kasumi.FreeBoundary.local_coasting_iff
