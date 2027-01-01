import horizon_start
import horizon_work
import horizon_inverse
import horizon_gradient

/-! A single Eulerian comparison velocity valid on a common time
neighbourhood along the observed motion. The time interval is obtained
by compactness, without prescribing how fast that motion follows the
comparison trajectory. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set Filter Traction
open scoped Topology

theorem compact_time {a : ℝ} {K : Set Vec} (hc : IsCompact K) {P : ℝ × Vec → Prop}
    (h : ∀ x ∈ K, ∀ᶠ q in 𝓝 (a,x), P q) :
    ∀ᶠ s in 𝓝 a, ∀ x ∈ K, P (s,x) := by
  have hK : ({a} : Set ℝ) ×ˢ K ⊆ interior {q | P q} := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    change s = a at hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u,w,hu,_,ha,hx,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hK
  filter_upwards [hu.mem_nhds (ha (mem_singleton a))] with s hs
  exact fun x h => interior_subset (hsub (show (s,x) ∈ u ×ˢ w from ⟨hs,hx h⟩))

/-- The laws hold throughout an open space-time neighbourhood of each
occupied point. The solid clause is anchored at the initial label. -/
theorem near_field_laws {b : Body} {c a : ℝ} {v : Vec → Vec} {x : Vec}
    {W : ℝ × Vec → Vec} (hd : Data b c v) (hx : x ∈ b.region)
    (hp : 0 < dilation c a) (hw : ContDiff ℝ 1 W)
    (he : ∀ᶠ q : ℝ × Vec in 𝓝 (a,x), W (q.1,(coast v).pos q.1 q.2) = v q.2) :
    ∀ᶠ q : ℝ × Vec in 𝓝 (a,(coast v).pos a x),
      trace (spatial (fun y => W (q.1,y)) q.2) = 3 * rate c q.1 ∧
      (x ∈ closure b.solid → spatial (fun y => W (q.1,y)) q.2 = rate c q.1 • eye) ∧
      fderiv ℝ W q (1,W q) = 0 := by
  have hn : (fderiv ℝ ((coast v).pos a) x).det ≠ 0 := by
    rw [Coasting.everywhere hd.smooth hd.compatible a x hx]
    exact pow_ne_zero 3 hp.ne'
  rw [← open_chart hd.smooth hn, eventually_map]
  have hs : ∀ᶠ z in 𝓝 x, Spectrum (spatial v z) c := mem_interior_iff_mem_nhds.mp (hd.spec hx)
  have hb : ∀ᶠ z in 𝓝 x, x ∈ closure b.solid → spatial v z = c • eye := by
    by_cases h : x ∈ closure b.solid
    · exact (show ∀ᶠ z in 𝓝 x, spatial v z = c • eye from
        mem_interior_iff_mem_nhds.mp (hd.solid h)).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hc : Continuous (dilation c) := continuous_const.add (continuous_const.mul continuous_id)
  have ht := hc.continuousAt.eventually (lt_mem_nhds hp)
  filter_upwards [he.eventually_nhds,continuous_fst.continuousAt.eventually ht,
    continuous_snd.continuousAt.eventually hs,continuous_snd.continuousAt.eventually hb]
    with q hq hqt hqs hqb
  have hl := field_laws hd.smooth hw hq hqt hqs
  exact ⟨hl.1, fun h => hl.2.1 (hqb h), hl.2.2⟩

theorem tube {m : Motion} {b : Body} {c T a : ℝ} {v : Vec → Vec}
    (h : Evolution m b c T v) (hd : Data b c v) (ha : Match m b v a)
    (hp : 0 < dilation c a) (hi : InjOn ((coast v).pos a) b.region) :
    ∃ W : ℝ × Vec → Vec, ContDiff ℝ 1 W ∧ (∀ x ∈ b.region, W (a,m.pos a x) = v x) ∧
      ∀ᶠ s in 𝓝 a, Laws m b c W s := by
  obtain ⟨W,hw,he⟩ := chart hd.smooth hi (by
    intro x hx
    rw [Coasting.everywhere hd.smooth hd.compatible a x hx]
    exact pow_ne_zero 3 hp.ne')
  refine ⟨W,hw,?_,?_⟩
  · intro x hx
    rw [ha.1 hx]
    exact (he x hx).self_of_nhds
  let D := fun q : ℝ × Vec => spatial (fun y => W (q.1,y)) (m.pos q.1 q.2)
  let F := fun q : ℝ × Vec => (q.1,m.pos q.1 q.2)
  have hc : Continuous F := continuous_fst.prodMk h.pos
  have hl : ∀ x ∈ b.region, ∀ᶠ q : ℝ × Vec in 𝓝 (a,x),
      trace (D q) = 3 * rate c q.1 ∧
      (x ∈ closure b.solid → D q = rate c q.1 • eye) ∧
      fderiv ℝ W (F q) (1,W (F q)) = 0 := by
    intro x hx
    have hu := near_field_laws hd hx hp hw (he x hx)
    rw [← ha.1 hx] at hu
    exact (hc.continuousAt (x := (a,x))).eventually hu
  have hregion : ∀ᶠ s in 𝓝 a, ∀ x ∈ b.region,
      trace (D (s,x)) = 3 * rate c s ∧ fderiv ℝ W (F (s,x)) (1,W (F (s,x))) = 0 :=
    compact_time b.compact (P := fun q =>
      trace (D q) = 3 * rate c q.1 ∧ fderiv ℝ W (F q) (1,W (F q)) = 0)
      fun x hx => (hl x hx).mono fun _ hq => ⟨hq.1,hq.2.2⟩
  have hsub : closure b.solid ⊆ b.region :=
    closure_minimal (fun _ hx => hx.1) b.compact.isClosed
  have hsolid := compact_time (a := a) (b.compact.of_isClosed_subset isClosed_closure hsub)
    (P := fun q => D q = rate c q.1 • eye)
    fun x hx => (hl x (hsub hx)).mono fun _ hq => hq.2.1 hx
  filter_upwards [hregion,hsolid] with s hs hb
  exact ⟨fun x hx => (hs x hx).1,fun x hx => hb x (subset_closure hx),fun x hx => (hs x hx).2⟩

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.compact_time
#print axioms Kasumi.FreeBoundary.Horizon.near_field_laws
#print axioms Kasumi.FreeBoundary.Horizon.tube
