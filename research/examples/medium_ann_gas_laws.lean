import medium_acc_bulk_trace

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Wave Driven

/-- In the ordered frame (radial, axial, azimuthal) and without an
azimuthal velocity, only radial momentum has a curvature source. -/
def hoop (k : Law) (K ρ : ℝ) : ℝ :=
  match k with
  | .momentum i => if i = 0 then K*ρ^2/2 else 0
  | _ => 0

structure TubeRates (K : ℝ) (ρ u w : ℝ → ℝ → ℝ) (t x : ℝ)
    (rt rx ut ux wt wx : ℝ) : Prop where
  densityT : HasDerivAt (fun s => ρ s x) rt t
  densityX : HasDerivAt (ρ t) rx x
  normalT : HasDerivAt (fun s => u s x) ut t
  normalX : HasDerivAt (u t) ux x
  tangentT : HasDerivAt (fun s => w s x) wt t
  tangentX : HasDerivAt (w t) wx x
  mass : x*(rt + u t x * rx + ρ t x * ux) + ρ t x*u t x = 0
  normal : ut + u t x * ux + K * rx = 0
  tangent : wt + u t x * wx = 0

theorem tube_currents {K : ℝ} {ρ u w : ℝ → ℝ → ℝ} {t x rt rx ut ux wt wx : ℝ}
    (h : TubeRates K ρ u w t x rt rx ut ux wt wx) (k : Law) :
    ∃ a b : ℝ,
      HasDerivAt (fun s => content k K (ρ s x) (u s x) (w s x)) a t ∧
      HasDerivAt (fun s => xCurrent k K (ρ t s) (u t s) (w t s)) b x ∧
      x*(a+b) + xCurrent k K (ρ t x) (u t x) (w t x) = hoop k K (ρ t x) := by
  have hp := ((h.densityX.pow 2).const_mul K).div_const 2
  cases k with
  | mass =>
    refine ⟨_,_,h.densityT,(h.normalX.mul h.densityX).add_const 0,?_⟩
    simp only [xCurrent,content,hoop]
    linear_combination h.mass
  | momentum i =>
    fin_cases i
    · refine ⟨_,_,h.densityT.mul h.normalT,
        (h.normalX.mul (h.densityX.mul h.normalX)).add hp,?_⟩
      norm_num [xCurrent,content,hoop]
      linear_combination u t x * h.mass + x * ρ t x * h.normal
    · refine ⟨_,_,h.densityT.mul h.tangentT,
        (h.normalX.mul (h.densityX.mul h.tangentX)).add_const 0,?_⟩
      norm_num [xCurrent,content,hoop]
      linear_combination w t x * h.mass + x * ρ t x * h.tangent
    · refine ⟨_,_,h.densityT.mul_const 0,
        (h.normalX.mul (h.densityX.mul_const 0)).add_const 0,?_⟩
      norm_num [xCurrent,content,hoop]
  | entropy =>
    refine ⟨_,_,h.densityT.mul_const (Real.log (K/2)),
      (h.normalX.mul (h.densityX.mul_const (Real.log (K/2)))).add_const 0,?_⟩
    simp only [xCurrent,content,hoop]
    linear_combination Real.log (K/2) * h.mass
  | energy =>
    have ht := (((h.densityT.pow 2).const_mul K).div_const 2).add
      ((h.densityT.mul ((h.normalT.pow 2).add (h.tangentT.pow 2))).div_const 2)
    have hx := hp.add ((h.densityX.mul ((h.normalX.pow 2).add (h.tangentX.pow 2))).div_const 2)
    refine ⟨_,_,ht,(h.normalX.mul hx).add (hp.mul h.normalX),?_⟩
    norm_num [xCurrent,content,hoop]
    linear_combination (K*ρ t x + (u t x ^ 2 + w t x ^ 2)/2) * h.mass +
      x * ρ t x * u t x * h.normal + x * ρ t x * w t x * h.tangent

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.tube_currents
