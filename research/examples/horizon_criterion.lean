import horizon_restart

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

/-- Single-valued velocity on occupied points. Different labels may in principle
occupy a point if they carry the same velocity. No Eulerian extension is required. -/
def Single (m : Motion) (b : Body) (t : ℝ) :=
  ∀ x ∈ b.region, ∀ y ∈ b.region, m.pos t x = m.pos t y → m.vel t x = m.vel t y

def Admissible (m : Motion) (b : Body) (c T : ℝ) (v : Vec → Vec) :=
  Evolution m b c T v ∧ ∀ s ∈ Icc 0 T, Single m b s

theorem single_of_inj (hi : InjOn (m.pos t) b.region) : Single m b t :=
  fun _ hx _ hy he => congrArg _ (hi hx hy he)

namespace Match

theorem injective (ha : Match m b v t) (hs : Single m b t) :
    InjOn ((coast v).pos t) b.region := by
  intro x hx y hy he
  have hm := hs x hx y hy ((ha.1 hx).trans (he.trans (ha.1 hy).symm))
  rw [ha.2 hx,ha.2 hy] at hm
  change x + t • v x = y + t • v y at he
  rw [hm] at he
  exact add_right_cancel he

end Match

/-- The predicted map or the observed velocity need only be unambiguous strictly
before the last time. The conclusion includes the limiting time itself. -/
theorem rigidity (h : Evolution m b c T v) (hd : Data b c v) (hb : b.region.Nonempty)
    (hi : ∀ s ∈ Ico 0 T, InjOn ((coast v).pos s) b.region ∨ Single m b s) :
    ∀ s ∈ Icc 0 T, Match m b v s := by
  have hz : Match m b v 0 := ⟨fun x hx => by simpa [coast] using h.start hx,h.speed⟩
  have hf : Icc 0 T ⊆ {s | Match m b v s} := by
    apply ((closed_times h).inter isClosed_Icc).Icc_subset_of_forall_exists_gt hz
    intro s hs y hy
    have hm : Match m b v s := hs.1
    have he := (hi s hs.2).elim id hm.injective
    obtain ⟨u,hu,hm'⟩ := restart h hd hb hm hs.2 he (show s < y from hy)
    exact ⟨u,hm',hu⟩
  exact fun _ hs => hf hs

theorem launch (hd : Data b c v) (hp : 0 < dilation c T) :
    Evolution (coast v) b c T v := by
  have hj (s : ℝ) : ∀ᵐ x ∂b.vol, jac (eye + s • spatial v x) = dilation c s ^ 3 := by
    filter_upwards [hd.compatible.1] with x hx using spectrum_jac hx s
  refine ⟨coast_sufficient hd.smooth (fun _ => positive_before hp) hj hd.compatible.2,
    fun x _ => by simp [coast],fun _ _ => rfl,?_,?_⟩
  · exact continuous_snd.add (continuous_fst.smul (hd.smooth.continuous.comp continuous_snd))
  · exact hd.smooth.continuous.comp continuous_snd

namespace Admissible

theorem exact (h : Admissible m b c T v) (hd : Data b c v)
    (hb : b.region.Nonempty) : ∀ s ∈ Icc 0 T, Match m b v s :=
  rigidity h.1 hd hb fun s hs => .inr (h.2 s ⟨hs.1,hs.2.le⟩)

theorem injective (h : Admissible m b c T v) (hd : Data b c v)
    (hb : b.region.Nonempty) (ht : t ∈ Icc 0 T) : InjOn (m.pos t) b.region := by
  have ha := h.exact hd hb t ht
  intro x hx y hy he
  exact ha.injective (h.2 t ht) hx hy ((ha.1 hx).symm.trans (he.trans (ha.1 hy)))

end Admissible

theorem lifespan (hd : Data b c v) (hb : b.region.Nonempty) (hT : 0 ≤ T) :
    (∃ m, Admissible m b c T v) ↔ 0 < dilation c T ∧ Separated v b T := by
  constructor
  · rintro ⟨m,h⟩
    have ht := right_mem_Icc.mpr hT
    exact ⟨(h.exact hd hb T ht).positive hd (h.1.regular _ ht) hb,
      separated_iff.mpr fun s hs => (h.exact hd hb s hs).injective (h.2 s hs)⟩
  · rintro ⟨hp,hi⟩
    exact ⟨coast v,launch hd hp,fun s hs => single_of_inj (separated_iff.mp hi s hs)⟩

theorem unique {n : Motion} (hd : Data b c v) (hb : b.region.Nonempty)
    (h : Admissible m b c T v) (k : Evolution n b c T v) (ht : t ∈ Icc 0 T) :
    EqOn (m.pos t) (n.pos t) b.region ∧ EqOn (m.vel t) (n.vel t) b.region := by
  have ha := h.exact hd hb
  have hn := rigidity k hd hb (fun s hs => .inl
    ((ha s ⟨hs.1,hs.2.le⟩).injective (h.2 s ⟨hs.1,hs.2.le⟩))) t ht
  exact ⟨(ha t ht).1.trans hn.1.symm,(ha t ht).2.trans hn.2.symm⟩

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.single_of_inj
#print axioms Kasumi.FreeBoundary.Horizon.Match.injective
#print axioms Kasumi.FreeBoundary.Horizon.rigidity
#print axioms Kasumi.FreeBoundary.Horizon.launch
#print axioms Kasumi.FreeBoundary.Horizon.Admissible.exact
#print axioms Kasumi.FreeBoundary.Horizon.Admissible.injective
#print axioms Kasumi.FreeBoundary.Horizon.lifespan
#print axioms Kasumi.FreeBoundary.Horizon.unique
