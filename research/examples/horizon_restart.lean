import horizon_stability
import horizon_tube

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

theorem constant_on {f : ℝ → Vec} (hd : ∀ s ∈ Icc a d, HasDerivAt f 0 s)
    (ht : t ∈ Icc a d) : f t = f a := by
  have hx (s) (hs : s ∈ Icc 0 (d-a)) : HasDerivAt (fun r => f (r+a)) 0 s := by
    have ha : s+a ∈ Icc a d := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa only [one_smul,Function.comp_def] using
      (hd _ ha).scomp s ((hasDerivAt_id' s).add_const a)
  have hu : t-a ∈ Icc 0 (d-a) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  simpa using Motion.Flow.fixed_value hx hu

theorem recover_path (h : Evolution m b c T v) (ha : Match m b v a) (hw : ContDiff ℝ 1 W)
    (hi : Icc a d ⊆ Icc 0 T) (hl : ∀ s ∈ Icc a d, Laws m b c W s)
    (hv : ∀ s ∈ Icc a d, ∀ x ∈ b.region, m.vel s x = W (s,m.pos s x))
    (ht : t ∈ Icc a d) : Match m b v t := by
  have hh (x) (hx : x ∈ b.region) (s) (hs : s ∈ Icc a d) :
      HasDerivAt (fun r => W (r,m.pos r x)) 0 s := by
    have hg := (hasDerivAt_id' s).prodMk ((h.regular s (hi hs)).kinematic x hx)
    refine ((hw.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s hg).congr_deriv ?_
    rw [hv s hs x hx]
    exact (hl s hs).path _ hx
  have he (s) (hs : s ∈ Icc a d) (x) (hx : x ∈ b.region) : m.vel s x = v x := by
    rw [hv s hs x hx,constant_on (hh x hx) hs,← hv a (left_mem_Icc.mpr (hs.1.trans hs.2)) x hx]
    exact ha.2 hx
  refine ⟨?_,fun x hx => he t ht x hx⟩
  intro x hx
  have hd (s) (hs : s ∈ Icc a d) :
      HasDerivAt (fun r => m.pos r x - r • v x) 0 s := by
    refine (((h.regular s (hi hs)).kinematic x hx).sub
      ((hasDerivAt_id' s).smul_const (v x))).congr_deriv ?_
    rw [he s hs x hx,one_smul,sub_self]
  have hp := constant_on hd ht
  change m.pos t x - t • v x = m.pos a x - a • v x at hp
  rw [ha.1 hx,coast,add_sub_cancel_right] at hp
  exact sub_eq_iff_eq_add.mp hp

/-- A right-hand continuation step. Only the launch map at time a has to be injective. -/
theorem restart (h : Evolution m b c T v) (hd : Data b c v) (hb : b.region.Nonempty)
    (ha : Match m b v a) (ht : a ∈ Ico 0 T) (hi : InjOn ((coast v).pos a) b.region)
    {y : ℝ} (hy : a < y) : ∃ s ∈ Ioc a y, Match m b v s := by
  have hp := ha.positive hd (h.regular a ⟨ht.1,ht.2.le⟩) hb
  obtain ⟨W,hw,hw₀,hl⟩ := tube h hd ha hp hi
  have hu : ∀ᶠ s in 𝓝 a, 0 < dilation c s :=
    (dilation_rate c a).continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨l,r,hr,hk⟩ := (hl.and hu).exists_Ioo_subset
  obtain ⟨s,hs,he⟩ := exists_between (lt_min (lt_min hy ht.2) hr.2)
  have hg : Icc a s ⊆ Icc 0 T := Icc_subset_Icc ht.1
    (he.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hz (u) (hu : u ∈ Icc a s) := hk (show u ∈ Ioo l r from
    ⟨hr.1.trans_le hu.1,hu.2.trans_lt (he.trans_le (min_le_right _ _))⟩)
  refine ⟨s,⟨hs,he.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩,?_⟩
  have hl' := fun u hu => (hz u hu).1
  exact recover_path h ha hw hg hl'
    (fun _ hu => recover_velocity h hd ha hw hw₀ hg (fun u hu => (hz u hu).2) hl' hu)
    (right_mem_Icc.mpr hs.le)

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.constant_on
#print axioms Kasumi.FreeBoundary.Horizon.recover_path
#print axioms Kasumi.FreeBoundary.Horizon.restart
