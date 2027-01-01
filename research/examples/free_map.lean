import free_profile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Global invertibility, transport of arbitrary sets and preservation of
the solid's neighbourhood of vanishing drift gradient. -/
noncomputable section
namespace Kasumi.FreeBoundary.Drift
open Coupled hiding elastic
open Set

variable (d : Drift)

/-- Translation along a possibly different line for each label. -/
def line (a : ℝ) : Vec ≃ₜ Vec where
  toFun x := x + a • d.U x
  invFun x := x + (-a) • d.U x
  left_inv x := by simp [d.shift]
  right_inv x := by simp only [d.shift]; simp
  continuous_toFun := continuous_id.add (d.smooth.continuous.const_smul _)
  continuous_invFun := continuous_id.add (d.smooth.continuous.const_smul _)

/-- Differentiate the drift invariance on each basis vector where the
drift gradient vanishes. The differential of the line map there is identity. -/
theorem shift_zero {x : Vec} (hx : spatial d.U x = 0) (a : ℝ) :
    spatial d.U (x + a • d.U x) = 0 := by
  have hf := (d.smooth.differentiable le_rfl x).hasFDerivAt
  have hv := (hasFDerivAt_id (𝕜 := ℝ) x).add (hf.const_smul a)
  have hg := (d.smooth.differentiable le_rfl _).hasFDerivAt.comp x hv
  have he : d.U ∘ (fun y : Vec => id y + a • d.U y) = d.U :=
    funext fun y => d.shift y a
  rw [he] at hg
  have hu (j : Axis) : fderiv ℝ d.U x (Pi.single j 1) = 0 :=
    funext fun i => congrFun (congrFun hx i) j
  funext i j
  have h := congrArg (fun L : Vec →L[ℝ] Vec => L (Pi.single j 1)) (hg.unique hf)
  simp only [id_eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,hu,smul_zero,add_zero] at h
  exact congrFun h i

theorem quiet_line {b : Body} (hq : d.quiet b) {x : Vec} (hx : x ∈ closure b.solid)
    (a : ℝ) : x + a • d.U x ∈ interior {y | spatial d.U y = 0} := by
  have hs : d.line a '' {y | spatial d.U y = 0} ⊆ {y | spatial d.U y = 0} := by
    rintro _ ⟨y,hy,rfl⟩
    exact d.shift_zero hy a
  apply interior_mono hs
  rw [← (d.line a).image_interior]
  exact ⟨x,hq hx,rfl⟩

def placement {c t : ℝ} (hp : dilation c t ≠ 0) : Vec ≃ₜ Vec :=
  (d.line (t / dilation c t)).trans (Homeomorph.smulOfNeZero _ hp)

theorem placement_eq {c t : ℝ} (hp : dilation c t ≠ 0) :
    ⇑(d.placement hp) = (d.flight c).pos t := by
  funext x
  change dilation c t • (x + (t / dilation c t) • d.U x) =
    dilation c t • x + t • d.U x
  rw [smul_add,smul_smul,mul_div_cancel₀ _ hp]

theorem flight_injective {c t : ℝ} (hp : dilation c t ≠ 0) :
    Function.Injective ((d.flight c).pos t) := by
  rw [← d.placement_eq hp]
  exact (d.placement hp).injective

theorem flight_interface {c t : ℝ} (hp : dilation c t ≠ 0) (S R : Set Vec) :
    frontier ((d.flight c).pos t '' S) ∩ frontier ((d.flight c).pos t '' R) =
      (d.flight c).pos t '' (frontier S ∩ frontier R) := by
  rw [← d.placement_eq hp,← (d.placement hp).image_frontier,
    ← (d.placement hp).image_frontier,Set.image_inter (d.placement hp).injective]


/-- A transverse profile can be any continuously differentiable scalar
function. Only the second reference coordinate enters the displacement. -/
def cross (g : ℝ → ℝ) (x : Vec) : Vec := Pi.single 0 (g (x 1))

theorem cross_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (cross g) := by
  let e : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) 0
  exact e.contDiff.comp (hg.comp (contDiff_apply ℝ ℝ 1))

theorem cross_gradient {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : Vec) (i j : Axis) :
    spatial (cross g) x i j = if i = 0 then (if j = 1 then deriv g (x 1) else 0) else 0 := by
  let e : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) 0
  have h := e.hasFDerivAt.comp x
    ((hg.differentiable le_rfl _).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 1 x))
  unfold spatial
  rw [show cross g = e ∘ g ∘ (fun y : Vec => y 1) from rfl,h.fderiv]
  change (Pi.single (0 : Axis) (deriv g (x 1) • (Pi.single j (1 : ℝ) : Vec) 1) : Vec) i = _
  simp [Pi.single_apply,eq_comm (a := (1 : Axis))]

def transverse (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) : Drift where
  U := cross g
  smooth := cross_smooth hg
  shift x a := by simp [cross,Pi.single_apply]
  div x := by simp [trace,Fin.sum_univ_three,cross_gradient hg]
  unit x a := by simp [jac,Matrix.det_fin_three,eye,cross_gradient hg]

theorem transverse_quiet {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {b : Body} {S : Set ℝ}
    (hs : IsOpen S) (hb : ∀ x ∈ closure b.solid, x 1 ∈ S)
    (hz : ∀ r ∈ S, deriv g r = 0) : (transverse g hg).quiet b := by
  intro x hx
  have he : (fun y : Vec => y 1) ⁻¹' S ⊆ {y | spatial (transverse g hg).U y = 0} := by
    intro y hy
    change spatial (cross g) y = 0
    funext i j
    simp [cross_gradient hg,hz _ hy]
  exact interior_maximal he (hs.preimage (continuous_apply _)) (hb x hx)

/-- A smooth profile that fixes all labels strictly below level zero in the
moving frame, and translates all labels above level one by the same amount. -/
def layer : Drift := transverse Real.smoothTransition
  (Real.smoothTransition.contDiff (n := 1))

theorem layer_quiet {b : Body} (hb : ∀ x ∈ closure b.solid, x 1 < 0) : layer.quiet b := by
  apply transverse_quiet _ (S := Iio 0) isOpen_Iio hb
  intro r hr
  have he : Real.smoothTransition =ᶠ[nhds r] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hr] with s hs using
      Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [he.deriv_eq,deriv_const]

/-- The signed area determinant of the images of three points on the
second axis. For nonzero time before collapse this detects actual bending
of any material interface containing those three labels. -/
theorem layer_bending (c t : ℝ) :
    let p := (layer.flight c).pos t
    let e : Vec := Pi.single 1 1
    (p (-e) 0 - p 0 0) * (p e 1 - p 0 1) - (p (-e) 1 - p 0 1) * (p e 0 - p 0 0) =
      dilation c t * t := by
  have hn : Real.smoothTransition (-1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [flight,layer,transverse,cross,Pi.single_apply,hn,
    Real.smoothTransition.zero,Real.smoothTransition.one]

end Kasumi.FreeBoundary.Drift
end
#print axioms Kasumi.FreeBoundary.Drift.shift_zero
#print axioms Kasumi.FreeBoundary.Drift.quiet_line
#print axioms Kasumi.FreeBoundary.Drift.placement_eq
#print axioms Kasumi.FreeBoundary.Drift.flight_injective
#print axioms Kasumi.FreeBoundary.Drift.flight_interface
#print axioms Kasumi.FreeBoundary.Drift.cross_smooth
#print axioms Kasumi.FreeBoundary.Drift.cross_gradient
#print axioms Kasumi.FreeBoundary.Drift.transverse_quiet
#print axioms Kasumi.FreeBoundary.Drift.layer_quiet
#print axioms Kasumi.FreeBoundary.Drift.layer_bending
