import medium_ann_load_model

/-! Integration in the material area label. The two normal stress
equations below do not prescribe either stress profile. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set Driven
open scoped Topology

def bandStress (ρ α μ Q H a y : ℝ) :=
  ρ/2*Real.log (Q+2*y)*a + loadBand ρ α μ H (Q+2*y)

def bandGradient (ρ α μ Q H a y : ℝ) :=
  (ρ*a+α*H)/(Q+2*y) - (ρ*H^2-4*μ*H)/(Q+2*y)^2

def springGradient (d : LoadModel) (Q y : ℝ) :=
  d.G*(1/(d.b^2+2*y) - (d.b^2+2*y)/(Q+2*y)^2)

def LoadBalance (d : LoadModel) (Q H a P g : ℝ) (T U : ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc 0 d.L, HasDerivAt T (bandGradient d.ρl d.α d.μ Q H a y) y) ∧
  (∀ y ∈ Icc d.L (d.L+d.A), HasDerivAt U
    (bandGradient d.ρs 0 d.η Q H a y + springGradient d Q y) y) ∧
  T 0 = -P ∧ U d.L = T d.L ∧ U (d.L+d.A) = g-P

variable {d : LoadModel} {Q y : ℝ}

theorem band_gradient (hq : 0 < Q) (hy : 0 ≤ y) (ρ α μ H a : ℝ) :
    HasDerivAt (bandStress ρ α μ Q H a) (bandGradient ρ α μ Q H a y) y := by
  have hz : 0 < Q+2*y := by positivity
  have hd := ((hasDerivAt_id' y).const_mul 2).const_add Q
  have hl := hd.log hz.ne'
  have hi := (hasDerivAt_const y (1:ℝ)).div hd hz.ne'
  refine (((hl.const_mul (ρ/2)).mul_const a).add
    ((hl.const_mul (α*H/2)).add (hi.const_mul ((ρ*H^2-4*μ*H)/2)))).congr_deriv ?_
  unfold bandGradient
  field_simp
  ring

theorem spring_gradient (d : LoadModel) (hq : 0 < Q) (hy : 0 < y) :
    HasDerivAt (loadSpring d Q) (springGradient d Q y) y := by
  have hz : 0 < Q+2*y := by positivity
  have hv : 0 < d.b^2+2*y := by positivity
  have hf := (hasDerivAt_id' y).const_mul 2
  have hd := hf.const_add Q
  have hr := hf.const_add (d.b^2)
  have hi := (hasDerivAt_const y (Q-d.b^2)).div hd hz.ne'
  refine ((((hr.log hv.ne').sub (hd.log hz.ne')).sub hi).const_mul (d.G/2)).congr_deriv ?_
  unfold springGradient
  field_simp
  ring

theorem stress_difference {f g w : ℝ → ℝ} {i j : ℝ} (hij : i < j)
    (hf : ∀ y ∈ Icc i j, HasDerivAt f (w y) y)
    (hg : ∀ y ∈ Icc i j, HasDerivAt g (w y) y) : f j-f i = g j-g i := by
  have hd (y) (hy : y ∈ Icc i j) : HasDerivAt (fun u => f u-g u) 0 y := by
    simpa only [sub_self] using (hf y hy).sub (hg y hy)
  obtain ⟨y,hy,e⟩ := exists_deriv_eq_slope (fun u => f u-g u) hij
    (fun x h => (hd x h).continuousAt.continuousWithinAt)
    (fun x h => (hd x (Ioo_subset_Icc_self h)).differentiableAt.differentiableWithinAt)
  rw [(hd y (Ioo_subset_Icc_self hy)).deriv, eq_div_iff (sub_pos.mpr hij).ne'] at e
  linarith

theorem load_reduction (hL : 0 < d.L) (hA : 0 < d.A) (hq : 0 < Q)
    (H a P g : ℝ) :
    (∃ T U, LoadBalance d Q H a P g T U) ↔ g = loadMass d Q*a + resistance d Q H := by
  let f := bandStress d.ρl d.α d.μ Q H a
  let k := fun y => bandStress d.ρs 0 d.η Q H a y + loadSpring d Q y
  have hf (y) (hy : y ∈ Icc 0 d.L) : HasDerivAt f (bandGradient d.ρl d.α d.μ Q H a y) y :=
    band_gradient hq hy.1 _ _ _ _ _
  have hk (y) (hy : y ∈ Icc d.L (d.L+d.A)) : HasDerivAt k
      (bandGradient d.ρs 0 d.η Q H a y + springGradient d Q y) y :=
    (band_gradient hq (hL.le.trans hy.1) _ _ _ _ _).add (spring_gradient d hq (hL.trans_le hy.1))
  have he : loadMass d Q*a + resistance d Q H =
      f d.L-f 0 + (k (d.L+d.A)-k d.L) := by
    dsimp only [f,k,loadMass,resistance,bandStress]
    rw [mul_zero,add_zero]
    ring
  rw [he]
  constructor
  · rintro ⟨T,U,hT,hU,hi,hm,ho⟩
    rw [← stress_difference hL hT hf,
      ← stress_difference (lt_add_of_pos_right _ hA) hU hk, hi,hm,ho]
    ring
  · intro hg
    let T := fun y => f y - f 0 - P
    refine ⟨T,fun y => k y - k d.L + T d.L,?_,?_,?_,?_,?_⟩
    · exact fun y hy => ((hf y hy).sub_const _).sub_const _
    · exact fun y hy => ((hk y hy).sub_const _).add_const _
    · simp [T]
    · simp
    · dsimp only [T]
      rw [hg]
      ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.band_gradient
#print axioms Kasumi.FreeBoundary.Medium.Annulus.spring_gradient
#print axioms Kasumi.FreeBoundary.Medium.Annulus.stress_difference
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_reduction
