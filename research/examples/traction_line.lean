import free_pde

/-! One-sided increments of a component of the initial velocity.
The derivative bound compares each point of the segment with its base. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set

theorem line_error {u : Vec → Vec} (hu : ContDiff ℝ 1 u) (p : Vec) (i j : Axis)
    {h K : ℝ} (hh : 0 < h) (hk : 0 ≤ K)
    (hc : ∀ s ∈ Icc (0:ℝ) h,
      |spatial u (p + s • (Pi.single j 1 : Vec)) i j - spatial u p i j| ≤ K*s) :
    |u (p + h • (Pi.single j 1 : Vec)) i - u p i - h * spatial u p i j| ≤ K*h^2/2 := by
  let e : Vec := Pi.single j 1
  let R := fun s : ℝ => u (p + s • e) i - u p i - s * spatial u p i j
  let D := fun s : ℝ => spatial u (p + s • e) i j - spatial u p i j
  have hR (s : ℝ) : HasDerivAt R (D s) s := by
    have hp : HasDerivAt (fun t : ℝ => p + t • e) e s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_add p
    have hd := (hu.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s hp
    simpa only [one_mul] using ((hasDerivAt_pi.mp hd i).sub_const (u p i)).sub
      ((hasDerivAt_id' s).mul_const (spatial u p i j))
  have bound (a : ℝ) (ha : |a| ≤ 1) : a * R h ≤ K*h^2/2 := by
    let F := fun s : ℝ => a * R s - K*s^2/2
    have hf (s : ℝ) : HasDerivAt F (a * D s - K*s) s := by
      refine (((hR s).const_mul a).sub ((((hasDerivAt_id' s).pow 2).const_mul K).div_const 2)
        ).congr_deriv ?_
      norm_num
      ring
    have hf' : Continuous F := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F (fun t => a * D t - K*t) hh
      hf'.continuousOn (fun t _ => hf t)
    have hs' : a * D s ≤ K*s := calc
      _ ≤ |a * D s| := le_abs_self _
      _ = |a| * |D s| := abs_mul _ _
      _ ≤ |a| * (K*s) := mul_le_mul_of_nonneg_left (hc s ⟨hs.1.le,hs.2.le⟩) (abs_nonneg _)
      _ ≤ K*s := mul_le_of_le_one_left (mul_nonneg hk hs.1.le) ha
    have hz : F 0 = 0 := by simp [F,R]
    rw [hz,sub_zero,sub_zero] at he
    have hle : F h / h ≤ 0 := he ▸ sub_nonpos.mpr hs'
    rw [div_le_iff₀ hh,zero_mul] at hle
    exact sub_nonpos.mp hle
  have hneg := bound (-1) (by norm_num)
  have hpos := bound 1 (by norm_num)
  change |R h| ≤ K*h^2/2
  rw [abs_le]
  constructor <;> linarith only [hneg,hpos]

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.line_error
