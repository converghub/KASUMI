import horizon_criterion
import horizon_shear

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

theorem local_existence (hd : Data b c v) (hb : b.region.Nonempty) :
    ∃ d : ℝ, 0 < d ∧ ∃ m, Admissible m b c d v := by
  obtain ⟨d,hp,hh⟩ := (local_coasting_iff hd.smooth hb).mpr hd.compatible
  obtain ⟨ha,_,hs⟩ := (coasting_iff hd.smooth hb hp).mp hh
  exact ⟨d,hp,(lifespan hd hb hp.le).mpr ⟨ha,hs⟩⟩

theorem image_eq (h : Admissible m b c T v) (hd : Data b c v) (hb : b.region.Nonempty)
    (ht : t ∈ Icc 0 T) {S : Set Vec} (hs : S ⊆ b.region) :
    m.pos t '' S = (coast v).pos t '' S := by
  exact Set.EqOn.image_eq ((h.exact hd hb t ht).1.mono hs)

theorem phases (h : Admissible m b c T v) (hd : Data b c v) (hb : b.region.Nonempty)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) {S R : Set Vec} (hs : S ⊆ b.region)
    (hr : R ⊆ b.region) (hm : MeasurableSet S) :
    frontier (m.pos t '' S) ∩ frontier (m.pos t '' R) =
      m.pos t '' (frontier S ∩ frontier R) ∧
    volume (m.pos t '' S) = ENNReal.ofReal (dilation c t ^ 3) * volume S := by
  have hu : frontier S ∩ frontier R ⊆ b.region :=
    inter_subset_left.trans (frontier_subset_closure.trans
      (closure_minimal hs b.compact.isClosed))
  obtain ⟨hp,hi⟩ := (lifespan hd hb hT.le).mp ⟨m,h⟩
  have hc := (coasting_iff hd.smooth hb hT).mpr ⟨hp,hd.compatible,hi⟩
  rw [image_eq h hd hb ht hs,image_eq h hd hb ht hr,image_eq h hd hb ht hu]
  exact ⟨hc.junction hd.smooth hb hT ht hs hr,(hc.geometry hd.smooth hb hT ht hs).2 hm⟩

/-- No restriction on overlaps or on the number of velocities at a point is
needed for this obstruction. Up to the first zero of the scale the predicted
map must stay injective. -/
theorem collapse_barrier (h : Evolution m b c T v) (hd : Data b c v) (hb : b.region.Nonempty)
    (hT : 0 ≤ T) (hi : ∀ s ∈ Icc 0 T, 0 < dilation c s → InjOn ((coast v).pos s) b.region) :
    0 < dilation c T := by
  by_contra! hn
  have hc : c < 0 := by
    by_contra! hh
    unfold dilation at hn
    linarith [mul_nonneg hh hT]
  let r := -1 / c
  have hr : dilation c r = 0 := by
    unfold dilation r
    rw [mul_div_cancel₀ _ hc.ne]; norm_num
  have ht : r ∈ Icc 0 T := by
    refine ⟨div_nonneg_of_nonpos (by norm_num) hc.le,(div_le_iff_of_neg hc).mpr ?_⟩
    unfold dilation at hn
    linarith
  have sub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have he : Evolution m b c r v :=
    ⟨⟨fun _ hs => h.regular _ (sub hs),fun _ hs => h.mass _ (sub hs),
      fun _ hs => h.momentum _ (sub hs),fun _ hs => h.energy _ (sub hs)⟩,
      h.start,h.speed,h.pos,h.vel⟩
  have hj (s) (hs : s ∈ Ico 0 r) : InjOn ((coast v).pos s) b.region := by
    apply hi s (sub ⟨hs.1,hs.2.le⟩)
    unfold dilation at *
    linarith [mul_lt_mul_of_neg_left hs.2 hc]
  have ha := rigidity he hd hb (fun s hs => .inl (hj s hs)) r (right_mem_Icc.mpr ht.1)
  exact (ha.positive hd (h.regular _ ht) hb).ne' hr

theorem shear_interval (hs : ∀ x ∈ closure b.solid, x 1 < 0 ∧ x 2 < 0)
    (hb : b.region.Nonempty) (hT : 0 ≤ T) :
    (∃ m, Evolution m b c T (Shear.v c)) ↔ 0 < dilation c T := by
  constructor
  · rintro ⟨m,h⟩
    exact collapse_barrier h (Shear.data hs c) hb hT
      (fun _ _ hp => (Shear.injective hp).injOn)
  · exact fun hp => ⟨_,launch (Shear.data hs c) hp⟩

theorem shear_admissible (hs : ∀ x ∈ closure b.solid, x 1 < 0 ∧ x 2 < 0)
    (hb : b.region.Nonempty) (hT : 0 ≤ T) (h : Evolution m b c T (Shear.v c)) :
    Admissible m b c T (Shear.v c) := by
  have hp := (shear_interval hs hb hT).mp ⟨m,h⟩
  have hi := separated_iff.mp (Shear.separated b hp)
  have ha := rigidity h (Shear.data hs c) hb (fun s hr => .inl (hi s ⟨hr.1,hr.2.le⟩))
  refine ⟨h,fun s ht => single_of_inj ?_⟩
  intro x hx y hy he
  exact hi s ht hx hy (((ha s ht).1 hx).symm.trans (he.trans ((ha s ht).1 hy)))

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.local_existence
#print axioms Kasumi.FreeBoundary.Horizon.image_eq
#print axioms Kasumi.FreeBoundary.Horizon.phases
#print axioms Kasumi.FreeBoundary.Horizon.collapse_barrier
#print axioms Kasumi.FreeBoundary.Horizon.shear_interval
#print axioms Kasumi.FreeBoundary.Horizon.shear_admissible
