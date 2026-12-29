import ImpactDrift
import ImpactSoftForward

/-! At a fixed receiver with an interior minimum there are
indistinguishable pairs of every sufficiently small prescribed width.
This is the lower-bound mechanism for a worst-case experiment. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set
open scoped Classical

def sweptBase (o : Shot) (L : Load) (g : ℝ) :=
  if h : g ∈ o.allowed then signal o L (o.material g h) else 0

variable {o : Shot} {L : Load} {a b c : Fluid} {t g : ℝ}

theorem gauge_material (L : Load) (h : g ∈ o.allowed) :
    sweptBase o L g = signal o L (o.material g h) := by rw [sweptBase,dif_pos h]

theorem gauge_value (L : Load) (ha : Fits o a) :
    sweptBase o L a.g.γ = signal o L a := by rw [gauge_material L ha.allowed,ha.recover]

theorem gauge_continuous (hs : L.Z o.d < o.Z) : ContinuousOn (sweptBase o L) o.allowed := by
  have hp := mul_pos (softForward_pos o L) (mismatch_pos hs)
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨_,div_pos hε hp,?_⟩
  intro y hy h
  rw [Real.dist_eq,gauge_material L hy,gauge_material L hx]
  apply lt_of_le_of_lt (soft_forward (Shot.fits hy) (Shot.fits hx) hs)
  rw [Real.dist_eq,lt_div_iff₀ hp,mul_comm] at h
  exact h

def interiorWidth (o : Shot) (c : Fluid) := min (c.g.γ-1) (o.G-c.g.γ)

theorem interior_pos (h : c.g.γ < o.G) : 0 < interiorWidth o c :=
  lt_min (sub_pos.mpr c.g.exponent) (sub_pos.mpr h)

theorem pitch_pair (hc : Fits o c) (hs : signal o L c = critical hc)
    (ht : 0 < t) (hu : t < interiorWidth o c) :
    ∃ a b : Fluid, Fits o a ∧ Fits o b ∧ b.g.γ-a.g.γ = t ∧
      a.g.γ < c.g.γ ∧ c.g.γ < b.g.γ ∧ signal o L a = signal o L b := by
  have hf := at_fold hc hs
  have hl : Icc (c.g.γ-t) (c.g.γ+t) ⊆ o.allowed := by
    intro z hz
    obtain ⟨hu,hv⟩ := lt_min_iff.mp hu
    exact o.open_allowed ⟨by linarith only [hz.1,hu],by linarith only [hz.2,hv]⟩
  have le : c.g.γ-t ≤ c.g.γ := sub_le_self _ ht.le
  have ge : c.g.γ ≤ c.g.γ+t := le_add_of_nonneg_right ht.le
  have hm (x : ℝ) (hx : x ∈ Icc (c.g.γ-t) (c.g.γ+t)) :
      sweptBase o L c.g.γ ≤ sweptBase o L x := by
    rw [gauge_value L hc,gauge_material L (hl hx)]
    exact sub_nonneg.mp ((mul_nonneg (gain_pos hf.1).le (sq_nonneg _)).trans
      (hf.2.2.1 _ (Shot.fits (hl hx))))
  let f := fun g => sweptBase o L (g+t) - sweptBase o L g
  have hd := gauge_continuous hf.1
  have ha : (Icc (c.g.γ-t) c.g.γ) ⊆ o.allowed :=
    (Icc_subset_Icc le_rfl ge).trans hl
  have he : MapsTo (fun g => g+t) (Icc (c.g.γ-t) c.g.γ) o.allowed :=
    fun g hg => hl ⟨hg.1.trans (le_add_of_nonneg_right ht.le),add_le_add_right hg.2 _⟩
  have hv : ContinuousOn f (Icc (c.g.γ-t) c.g.γ) :=
    (hd.comp (continuous_id.add continuous_const).continuousOn he).sub (hd.mono ha)
  have h₀ : 0 ∈ Icc (f (c.g.γ-t)) (f c.g.γ) := by
    simp only [f,sub_add_cancel]
    exact ⟨sub_nonpos.mpr (hm _ ⟨le_rfl,le.trans ge⟩),sub_nonneg.mpr (hm _ ⟨le.trans ge,le_rfl⟩)⟩
  obtain ⟨g,hg,eq⟩ := intermediate_value_Icc le hv h₀
  dsimp only [f] at eq
  rw [sub_eq_zero,gauge_material L (he hg),gauge_material L (ha hg)] at eq
  have h₁ := Shot.fits (ha hg)
  have h₂ := Shot.fits (he hg)
  have ne : g ≠ c.g.γ := by
    intro e
    have h₃ := (hf.2.2.2 _ h₂).mp (eq.trans (congrArg (signal o L) (h₁.unique hc e)))
    exact (ne_of_lt (lt_add_of_pos_right g ht)) ((congrArg (fun z : Fluid => z.g.γ) h₃).trans e.symm).symm
  have ne' : g+t ≠ c.g.γ := by
    intro e
    have h₃ := (hf.2.2.2 _ h₁).mp (eq.symm.trans (congrArg (signal o L) (h₂.unique hc e)))
    exact ne (congrArg (fun z : Fluid => z.g.γ) h₃)
  exact ⟨_,_,h₁,h₂,add_sub_cancel_left g t,hg.2.lt_of_ne ne,
    (sub_le_iff_le_add.mp hg.1).lt_of_ne (Ne.symm ne'),eq.symm⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.gauge_material
#print axioms Kasumi.Impact.Echo.gauge_value
#print axioms Kasumi.Impact.Echo.gauge_continuous
#print axioms Kasumi.Impact.Echo.interior_pos
#print axioms Kasumi.Impact.Echo.pitch_pair
