import free_pde

/-! First variation of the finite-strain stress at an undeformed placement.
Time and label derivatives are interchanged using the joint regularity of
the placement. The velocity law is needed only at the initial time. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled Finset

def shearSpeed (v : Vec → Vec) (x : Vec) : ℝ :=
  2 * (spatial v x 0 1 + spatial v x 1 0)

theorem stress_tangent {F : ℝ → Mat} {B : Mat} (h0 : F 0 = eye)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (B i j) 0) (i j : Axis) :
    HasDerivAt (fun s => shearStress (F s) i j)
      (2 * deviator (fun a b => B a b + B b a) i j) 0 := by
  let H : Mat := fun a b => B a b + B b a
  have hz : shearStrain eye = 0 := by
    simpa only [one_smul] using shear_scale 1
  have hg (a b : Axis) :
      HasDerivAt (fun s => gram (F s) (F s) a b) (H a b) 0 := by
    refine (HasDerivAt.sum (u := univ) fun k _ => (hF k a).mul (hF k b)).congr_deriv ?_
    simp [h0,H,eye,sum_add_distrib,mul_ite,ite_mul,add_comm]
  have ht : HasDerivAt (fun s => trace (gram (F s) (F s))) (trace H) 0 :=
    HasDerivAt.sum (u := univ) fun k _ => hg k k
  have hs (a b : Axis) :
      HasDerivAt (fun s => shearStrain (F s) a b) (deviator H a b) 0 :=
    (hg a b).sub ((ht.div_const 3).mul_const (eye a b))
  have hp (a b : Axis) :
      HasDerivAt (fun s => piola (F s) a b) (2 * deviator H a b) 0 := by
    refine ((HasDerivAt.sum (u := univ) fun k _ =>
      (hF a k).mul (hs k b)).const_mul 2).congr_deriv ?_
    simp [hz,h0,eye,ite_mul]
  refine (HasDerivAt.sum (u := univ) fun k _ => (hp i k).mul (hF j k)).congr_deriv ?_
  simp [piola,stretch,hz,h0,eye,mul_ite,H]

theorem tensor_rate (m : Motion)
    (hc : ContDiff ℝ 2 (fun p : ℝ × Vec => m.pos p.1 p.2))
    (hi : m.pos 0 = id) (hv : ∀ x, HasDerivAt (fun s => m.pos s x) (m.vel 0 x) 0)
    (x : Vec) (i j : Axis) : HasDerivAt (fun s => shearStress (m.F s x) i j)
      (2 * deviator (fun a b => spatial (m.vel 0) x a b + spatial (m.vel 0) x b a) i j) 0 := by
  have h0 : m.F 0 x = eye := by
    change spatial (m.pos 0) x = eye
    rw [hi,spatial_id]
  have hF (i j : Axis) :
      HasDerivAt (fun s => m.F s x i j) (spatial (m.vel 0) x i j) 0 := by
    have h := Evolve.Solid.mixed_rate (χ := m.pos) (t := 0) (a := x)
      hc.contDiffAt (Pi.single j 1)
    rw [show (fun y => deriv (fun s => m.pos s y) 0) = m.vel 0 from
      funext fun y => (hv y).deriv] at h
    exact hasDerivAt_pi.mp h i
  exact stress_tangent (F := fun s => m.F s x) h0 hF i j

theorem tensor_smooth (m : Motion)
    (hc : ContDiff ℝ 2 (fun p : ℝ × Vec => m.pos p.1 p.2)) :
    ∀ i j : Axis, ContDiff ℝ 1 (fun p : ℝ × Vec => shearStress (m.F p.1 p.2) i j) := by
  let F := fun p : ℝ × Vec => m.F p.1 p.2
  have hF (i j : Axis) : ContDiff ℝ 1 (fun p => F p i j) := by
    have he (p : ℝ × Vec) :
        F p i j = fderiv ℝ (Function.uncurry m.pos) p (0,Pi.single j 1) i := by
      change fderiv ℝ (m.pos p.1) p.2 (Pi.single j 1) i = _
      rw [(Evolve.Solid.slice (u := m.pos) (t := p.1) (a := p.2)
        (hc.differentiable (by norm_num) p)).fderiv]
      rfl
    simp_rw [he]
    exact contDiff_pi.mp ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := ((0,Pi.single j 1) : ℝ × Vec)))) i
  have hg (a b : Axis) : ContDiff ℝ 1 (fun p => gram (F p) (F p) a b) :=
    ContDiff.sum (s := univ) fun k _ => (hF k a).mul (hF k b)
  have ht : ContDiff ℝ 1 (fun p => trace (gram (F p) (F p))) :=
    ContDiff.sum (s := univ) fun k _ => hg k k
  have hs (a b : Axis) : ContDiff ℝ 1 (fun p => shearStrain (F p) a b) :=
    (hg a b).sub ((ht.div_const 3).mul (contDiff_const (c := eye a b)))
  have hp (a b : Axis) : ContDiff ℝ 1 (fun p => piola (F p) a b) :=
    (contDiff_const (c := (2 : ℝ))).mul
      (ContDiff.sum (s := univ) fun k _ => (hF a k).mul (hs k b))
  exact fun i j => ContDiff.sum (s := univ) fun k _ => (hp i k).mul (hF j k)

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.stress_tangent
#print axioms Kasumi.FreeBoundary.Traction.tensor_rate
#print axioms Kasumi.FreeBoundary.Traction.tensor_smooth
