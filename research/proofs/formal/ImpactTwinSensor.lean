import ImpactTwinRoots

/-! Pointwise detection by the two scalar channels in the actual
masked records. Density alone misses exactly two rays. Axial velocity
alone misses the middle ray and the entire contact plateau. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Set

def velocityZone (T : Stack) (z : X) :=
  0 < z 0 ∧ firstRay T * z 0 < z 1 ∧ z 1 < lastRay T * z 0

def twoRead (C : Capture) (j i : Bool) (z : X) :=
  let B := sample C j i z
  (B.v z 0,B.ρ z)

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {x y s : ℝ} {z : X}

namespace Twin

variable (p : Twin o a b S T)
include p

theorem normal_after (h : lastRay T ≤ s) : normal S s = normal T s := by
  have hk : lastRay S ≤ s := p.tips.le.trans h
  rw [normal,normal,ray_after hk,ray_after h,(line_end p.released.1).1,
    (line_end p.released.2).1,p.common.water]

theorem velocity_inside (h : velocityZone T z) : changed S T z :=
  ⟨h.1,h.2.1,(h.2.2.trans (mul_lt_mul_of_pos_right p.nested.2.2.2 h.1)).le⟩

theorem read_rays (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish)
    (h : changed S T z) :
    let B := sample (record d u) j i z
    let C := sample (record d v) j i z
    let s := z 1 / z 0
    firstRay T < s ∧ s ≤ S.water.v ∧
      B.v z 0 = normal S s ∧ C.v z 0 = normal T s ∧
      B.ρ z = massDensity S s ∧ C.ρ z = massDensity T s := by
  have ht := h.1
  have hr := (div_mul_cancel₀ (z 1) ht.ne').symm
  have hx := (div_le_iff₀ ht).mpr h.2.2
  have hy : z 1 / z 0 ≤ T.water.v := by rw [←p.common.water]; exact hx
  obtain ⟨h₁,h₂⟩ := ray_sample d u j i p.released.1 ht he hr hx
  obtain ⟨h₃,h₄⟩ := ray_sample d v j i p.released.2 ht (he.trans_eq w.finish) hr hy
  exact ⟨(lt_div_iff₀ ht).mpr h.2.1,hx,h₁,h₃,h₂,h₄⟩

theorem density_test (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish)
    (q : DensityRays S T x y) :
    (sample (record d u) j i z).ρ z ≠ (sample (record d v) j i z).ρ z ↔
      changed S T z ∧ z 1 ≠ x * z 0 ∧ z 1 ≠ y * z 0 := by
  by_cases h : changed S T z
  · obtain ⟨hl,_,_,_,h₁,h₂⟩ := p.read_rays w d j i he h
    rw [h₁,h₂,ne_eq,(q.signs _ hl).2.1,div_eq_iff h.1.ne',div_eq_iff h.1.ne',
      not_or,and_iff_right h]
  rw [p.outside w d j i he h]
  exact iff_of_false (not_not.mpr rfl) (fun k => h k.1)

theorem velocity_test (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish) :
    (sample (record d u) j i z).v z 0 ≠ (sample (record d v) j i z).v z 0 ↔
      velocityZone T z ∧ z 1 ≠ velocityRay S T * z 0 := by
  by_cases h : changed S T z
  · obtain ⟨hl,_,h₁,h₂,_⟩ := p.read_rays w d j i he h
    rw [h₁,h₂]
    rcases lt_or_ge (z 1) (lastRay T * z 0) with k|k
    · have hv : velocityZone T z := ⟨h.1,h.2.1,k⟩
      rw [ne_eq,(p.normal_split ⟨hl,(div_lt_iff₀ h.1).mpr k⟩).2.1,
        div_eq_iff h.1.ne',and_iff_right hv]
    exact iff_of_false (not_not.mpr (p.normal_after ((le_div_iff₀ h.1).mpr k)))
      (fun e => (not_lt.mpr k) e.1.2.2)
  rw [p.outside w d j i he h]
  exact iff_of_false (not_not.mpr rfl) (fun k => h (p.velocity_inside k.1))

theorem two_test (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish) :
    twoRead (record d u) j i z ≠ twoRead (record d v) j i z ↔ changed S T z := by
  refine ⟨fun h => by_contra fun k => h (by rw [twoRead,twoRead,p.outside w d j i he k]),?_⟩
  intro h e
  obtain ⟨hl,_,h₁,h₂,h₃,h₄⟩ := p.read_rays w d j i he h
  simp only [twoRead,Prod.mk.injEq,h₁,h₂,h₃,h₄] at e
  rcases lt_or_ge (z 1 / z 0) (lastRay T) with hr|hr
  · exact (p.velocity_density ⟨hl,hr⟩).elim (fun k => k e.1) (fun k => k.ne e.2)
  have k := p.late_gap hr
  rw [logGap,e.2,sub_self] at k
  exact lt_irrefl _ k

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Twin.normal_after
#print axioms Kasumi.Impact.Echo.Twin.velocity_inside
#print axioms Kasumi.Impact.Echo.Twin.read_rays
#print axioms Kasumi.Impact.Echo.Twin.density_test
#print axioms Kasumi.Impact.Echo.Twin.velocity_test
#print axioms Kasumi.Impact.Echo.Twin.two_test
