import ImpactTwinSensor

/-! Calibrated four-volumes in the common observation box. On the
unit transverse square, multiplying the speed span by the integral
of time gives the physical measure. A finite set of rays costs zero. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Wedge Set MeasureTheory

variable {S : Stack} {l r a b : ℝ}

def seen (v : Window S) (a b : ℝ) (P : X → Prop) :=
  v.box ∩ {z | z 0 ∈ Icc a b ∧ P z}

def spanVolume (a b l r : ℝ) := (r-l)*(b^2-a^2)/2

theorem wedge_measure (ha : 0 ≤ a) (hb : a ≤ b) (hw : l ≤ r) :
    volume.real (region a b (path 0 0 l) (path 0 0 r)) = spanVolume a b l r := by
  have ho : Ordered a b (path 0 0 l) (path 0 0 r) := by
    intro t ht
    simp only [path_pos,zero_add,sub_zero]
    exact mul_le_mul_of_nonneg_right hw (ha.trans ht.1)
  have hu := bulk_change ho (continuous_const (y := (1:ℝ)))
  have hf : (∫ t in a..b, (r-l)*t) = spanVolume a b l r := by
    have hd (t : ℝ) (_ : t ∈ uIcc a b) :
        HasDerivAt (fun t => (r-l)*t^2/2) ((r-l)*t) t := by
      apply ((((hasDerivAt_id' t).pow 2).const_mul (r-l)).div_const 2).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable a b),spanVolume]
    ring
  have hs := Release.product hb (fun t => (r-l)*t) (fun _ => 1)
  simp only [width,path_pos,sub_zero,zero_add,←sub_mul,bulk,setIntegral_const,smul_eq_mul,
    mul_one] at hu
  simp only [mul_one,hf,intervalIntegral.integral_const,sub_zero,one_smul] at hs
  exact hu.trans hs

theorem omit_ray (v : Window S) (s : ℝ) :
    ∀ᵐ z ∂volume, z ∈ v.box → z 1 ≠ s * z 0 := by
  rw [ae_iff]
  refine measure_mono_null ?_ (Partition.thin v.start v.finish (path 0 0 s))
  intro z hz
  by_contra h
  apply hz
  intro hv he
  apply h
  refine ⟨hv.1,?_,hv.2.2⟩
  rw [path_pos,zero_add,sub_zero,he]
  exact ⟨le_rfl,le_rfl⟩

theorem covered (v : Window S) (ho : S.Oriented) (hn : S.gas.delta S.liquid.load < 0)
    (ha : 0 ≤ a) (hb : b ≤ v.finish) (hl : firstRay S ≤ l) (hr : r ≤ S.water.v) :
    region a b (path 0 0 l) (path 0 0 r) ⊆ v.box := by
  intro z hz
  have ht := ha.trans hz.1.1
  have he := hz.1.2.trans hb
  have hw := v.reflected hn.ne le_rfl le_rfl _ ⟨ht,he⟩
  have hx := contact_bound v ho ht he
  have hy := hz.2.1
  simp only [path_pos,zero_add,sub_zero,mem_Icc] at hw hx hy
  refine ⟨⟨v.early.le.trans ht,he⟩,⟨?_,?_⟩,hz.2.2⟩
  · exact hw.trans ((mul_le_mul_of_nonneg_right hl ht).trans hy.1)
  rw [still_pos]
  exact hy.2.trans ((mul_le_mul_of_nonneg_right hr ht).trans hx)

theorem measured_region (v : Window S) (ho : S.Oriented) (hn : S.gas.delta S.liquid.load < 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ v.finish)
    (hl : firstRay S ≤ l) (hw : l ≤ r) (hr : r ≤ S.water.v) (P : X → Prop)
    (hp : ∀ᵐ z ∂volume, z ∈ v.box → (P z ↔ 0 < z 0 ∧ l * z 0 < z 1 ∧ z 1 ≤ r * z 0)) :
    volume.real (seen v a b P) = spanVolume a b l r := by
  have hs : seen v a b P =ᵐ[volume] region a b (path 0 0 l) (path 0 0 r) := by
    filter_upwards [hp,omit_ray v l] with z hz he
    apply propext
    constructor
    · rintro ⟨hv,ht,h⟩
      obtain ⟨_,h₁,h₂⟩ := (hz hv).mp h
      refine ⟨ht,?_,hv.2.2⟩
      simp only [path_pos,zero_add,sub_zero]
      exact ⟨h₁.le,h₂⟩
    intro h
    have hv := covered v ho hn ha hb hl hr h
    have ht := ha.trans h.1.1
    have hx := h.2.1
    simp only [path_pos,zero_add,sub_zero,mem_Icc] at hx
    have hy := hx.1.lt_of_ne (he hv).symm
    refine ⟨hv,h.1,(hz hv).mpr ⟨ht.lt_of_ne ?_,hy,hx.2⟩⟩
    intro e
    have h' := hy.trans_le hx.2
    rw [←e,mul_zero,mul_zero] at h'
    exact lt_irrefl _ h'
  rw [Measure.real,measure_congr hs]
  exact wedge_measure ha hab hw

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.wedge_measure
#print axioms Kasumi.Impact.Echo.omit_ray
#print axioms Kasumi.Impact.Echo.covered
#print axioms Kasumi.Impact.Echo.measured_region
