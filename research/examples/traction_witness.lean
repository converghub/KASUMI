import traction_sample

/-! Each signed error fraction in the four-reading bound can be realized by
a quadratic velocity field. These fields meet the data and variation bounds.
Their construction uses no equation of motion. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set

theorem quadratic_readings (a b h ε K z : ℝ) (hh : 0 < h) (he : 0 ≤ ε)
    (hk : 0 ≤ K) (hz : |z| ≤ 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ |a - g 0| ≤ ε ∧ |b - g h| ≤ ε ∧
      (∀ s ∈ Icc (0:ℝ) h, |deriv g s - deriv g 0| ≤ K*s) ∧
      h * deriv g 0 = b - a - z*(2*ε + K*h^2/2) := by
  let d := (b - a - z*(2*ε + K*h^2/2))/h
  let g := fun s : ℝ => a + z*ε + d*s + z*K*s^2/2
  have e : |z*ε| ≤ ε := by
    rw [abs_mul,abs_of_nonneg he]
    exact mul_le_of_le_one_left he hz
  have eg : g h = b - z*ε := by
    unfold g d
    rw [div_mul_cancel₀ _ hh.ne']
    ring
  have hd (s : ℝ) : deriv g s = d + z*(K*s) := by
    have hs := hasDerivAt_id' s
    refine HasDerivAt.deriv ?_
    refine (((hs.const_mul d).const_add (a + z*ε)).add
      (((hs.pow 2).const_mul (z*K)).div_const 2)).congr_deriv ?_
    norm_num
    ring
  have hg : ContDiff ℝ 1 g :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).add
      ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)
  refine ⟨g,hg,?_,?_,?_,?_⟩
  · rw [show a - g 0 = -(z*ε) by unfold g; ring,abs_neg]
    exact e
  · rw [eg,sub_sub_cancel]
    exact e
  · intro s hs
    rw [hd,hd,mul_zero,mul_zero,add_zero,add_sub_cancel_left,abs_mul,
      abs_of_nonneg (mul_nonneg hk hs.1)]
    exact mul_le_of_le_one_left (mul_nonneg hk hs.1) hz
  · rw [hd,mul_zero,mul_zero,add_zero]
    exact mul_div_cancel₀ _ hh.ne'

theorem component_on_ray {u : Vec → Vec} (hu : ContDiff ℝ 1 u) (p : Vec) (i j : Axis)
    {g : ℝ → ℝ} (hg : ∀ s : ℝ, u (p + s • (Pi.single j 1 : Vec)) i = g s) (s : ℝ) :
    spatial u (p + s • (Pi.single j 1 : Vec)) i j = deriv g s := by
  let e : Vec := Pi.single j 1
  have hp : HasDerivAt (fun t : ℝ => p + t • e) e s := by
    simpa using ((hasDerivAt_id' s).smul_const e).const_add p
  have hd := (hu.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s hp
  rw [← funext hg]
  exact (hasDerivAt_pi.mp hd i).deriv.symm

theorem realize (r : Reading) (p : Vec) (hh : 0 < r.h) (he : 0 ≤ r.epsilon)
    (hx : 0 ≤ r.Kx) (hy : 0 ≤ r.Ky) (z : ℝ) (hz : |z| ≤ 1) :
    ∃ u : Vec → Vec, ContDiff ℝ 1 u ∧ r.Fits p u ∧
      r.h * (spatial u p 0 1 + spatial u p 1 0) = r.increment - z*r.allowance := by
  obtain ⟨f,hf,hf₀,hf₁,hfd,hfx⟩ :=
    quadratic_readings r.ux0 r.ux_y r.h r.epsilon r.Kx z hh he hx hz
  obtain ⟨g,hg,hg₀,hg₁,hgd,hgy⟩ :=
    quadratic_readings r.uy0 r.uy_x r.h r.epsilon r.Ky z hh he hy hz
  let e (i : Axis) : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) i
  let u := fun x : Vec => e 0 (f (x 1 - p 1)) + e 1 (g (x 0 - p 0))
  have hu : ContDiff ℝ 1 u := ((e 0).contDiff.comp
    (hf.comp ((contDiff_apply ℝ ℝ 1).sub contDiff_const))).add
    ((e 1).contDiff.comp (hg.comp ((contDiff_apply ℝ ℝ 0).sub contDiff_const)))
  have hx' (s : ℝ) : u (p + s • (Pi.single 1 1 : Vec)) 0 = f s := by
    simp [u,e,Pi.single_apply]
  have hy' (s : ℝ) : u (p + s • (Pi.single 0 1 : Vec)) 1 = g s := by
    simp [u,e,Pi.single_apply]
  have dx := component_on_ray hu p 0 1 hx'
  have dy := component_on_ray hu p 1 0 hy'
  have dx₀ : spatial u p 0 1 = deriv f 0 := by simpa using dx 0
  have dy₀ : spatial u p 1 0 = deriv g 0 := by simpa using dy 0
  refine ⟨u,hu,⟨hh,hx,hy,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rwa [show u p 0 = f 0 by simpa using hx' 0]
  · rwa [show u p 1 = g 0 by simpa using hy' 0]
  · rwa [hx']
  · rwa [hy']
  · intro s hs
    rw [dx,dx₀]
    exact hfd s hs
  · intro s hs
    rw [dy,dy₀]
    exact hgd s hs
  · rw [dx₀,dy₀,mul_add,hfx,hgy,Reading.increment,Reading.allowance]
    ring

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.quadratic_readings
#print axioms Kasumi.FreeBoundary.Traction.component_on_ray
#print axioms Kasumi.FreeBoundary.Traction.realize
