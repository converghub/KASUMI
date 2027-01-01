import free_corrected
import free_map
import free_path

/-! First exit for the entire closed solid. The quiet region is a condition
on the initial data. Staying in it is a conclusion for all solutions. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion.Flow
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {b : Body} {d : Drift} {c T t : ℝ}

theorem restrict_time (h : m.Flow b d c T) (ht : t ≤ T) : m.Flow b d c t where
  regular s hs := h.regular s ⟨hs.1,hs.2.trans ht⟩
  mass s hs := h.mass s ⟨hs.1,hs.2.trans ht⟩
  momentum s hs := h.momentum s ⟨hs.1,hs.2.trans ht⟩
  energy s hs := h.energy s ⟨hs.1,hs.2.trans ht⟩
  joint := h.joint
  start := h.start
  speed := h.speed
  frameMass s hs := h.frameMass s ⟨hs.1,hs.2.trans ht⟩
  frameMomentum s hs := h.frameMomentum s ⟨hs.1,hs.2.trans ht⟩

theorem before_exit (h : m.Flow b d c T) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t)
    (hq : ∀ s ∈ Ico 0 t, ∀ x ∈ b.solid, spatial d.U (m.Y c s x) = 0)
    {x : Vec} (hx : x ∈ b.region) : m.pos t x = (d.flight c).pos t x := by
  rcases ht.1.eq_or_lt with hz|hz
  · rw [← hz,h.start x hx]
    simp [Drift.flight,dilation]
  have ha : EqOn (fun s => m.pos s x) (fun s => (d.flight c).pos s x) (Ico 0 t) := by
    intro u hu
    have k := h.restrict_time (hu.2.le.trans ht.2)
    have hu' := right_mem_Icc.mpr hu.1
    have hw := positive_before hp (show u ∈ Icc 0 t from ⟨hu.1,hu.2.le⟩)
    have hs (v) (hv : v ∈ Icc 0 u) := hq v ⟨hv.1,hv.2.trans_lt hu.2⟩
    exact (k.trace_path hu' hw (fun _ => k.match_drift (fun _ => positive_before hw) hs) hx).1
  have hl : Continuous (fun s => m.pos s x) :=
    h.joint.comp (continuous_id.prodMk continuous_const)
  have hr : Continuous (fun s => (d.flight c).pos s x) := by
    simp only [Drift.flight,dilation]
    fun_prop
  exact ha.of_subset_closure hl.continuousOn hr.continuousOn Ico_subset_Icc_self
    (by rw [closure_Ico hz.ne]) (right_mem_Icc.mpr ht.1)

/-- There cannot be a first time and label at which the solid leaves
the interior of the zero-gradient set in normalized coordinates. -/
theorem stays (h : m.Flow b d c T) (hq : d.quiet b)
    (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) :
    ∀ s ∈ Icc 0 T, ∀ x ∈ closure b.solid,
      m.Y c s x ∈ interior {y | spatial d.U y = 0} := by
  let K := Icc 0 T ×ˢ closure b.solid
  let f : ℝ × Vec → Vec := fun p => m.Y c p.1 p.2
  let O := interior {y | spatial d.U y = 0}
  have hb : closure b.solid ⊆ b.region :=
    closure_minimal inter_subset_left b.compact.isClosed
  have hk : IsCompact K := isCompact_Icc.prod (b.compact.of_isClosed_subset isClosed_closure hb)
  have hf : ContinuousOn f K := h.joint_frame hp _
  have he : IsCompact (K ∩ f ⁻¹' Oᶜ) := hk.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hk.isClosed isOpen_interior.isClosed_compl) inter_subset_left
  intro s hs x hx
  by_contra hn
  obtain ⟨u,⟨⟨t,y⟩,⟨⟨ht,hy⟩,hn'⟩,rfl⟩,least⟩ :=
    (he.image continuous_fst).exists_isLeast ⟨s,⟨(s,x),⟨⟨hs,hx⟩,hn⟩,rfl⟩⟩
  have ha (v) (hv : v ∈ Ico 0 t) (z) (hz : z ∈ b.solid) :
      spatial d.U (m.Y c v z) = 0 := by
    have ho : m.Y c v z ∈ O := by
      by_contra had
      exact (not_le.mpr hv.2) (least ⟨(v,z),⟨⟨⟨hv.1,hv.2.le.trans ht.2⟩,
        subset_closure hz⟩,had⟩,rfl⟩)
    exact show m.Y c v z ∈ {y | spatial d.U y = 0} from interior_subset ho
  have eq := h.before_exit ht (hp t ht) ha (hb hy)
  apply hn'
  change (dilation c t)⁻¹ • m.pos t y ∈ O
  rw [eq]
  change (d.flight c).Y c t y ∈ O
  rw [d.flight_Y c t (hp t ht)]
  exact d.quiet_line hq hy _

theorem trajectory (h : m.Flow b d c T) (hq : d.quiet b)
    (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t) {x : Vec} (hx : x ∈ b.region) :
    m.pos t x = (d.flight c).pos t x ∧ m.vel t x = d.launch c x := by
  have k := h.restrict_time ht.2
  have ha (s) (hs : s ∈ Icc 0 t) := positive_before hp hs
  have hn := k.stays hq ha
  exact h.trace_path ht hp (fun _ => k.match_drift ha fun s hs x hx =>
    show m.Y c s x ∈ {y | spatial d.U y = 0} from interior_subset (hn s hs x (subset_closure hx))) hx

end Kasumi.FreeBoundary.Motion.Flow
end
#print axioms Kasumi.FreeBoundary.Motion.Flow.restrict_time
#print axioms Kasumi.FreeBoundary.Motion.Flow.before_exit
#print axioms Kasumi.FreeBoundary.Motion.Flow.stays
#print axioms Kasumi.FreeBoundary.Motion.Flow.trajectory
