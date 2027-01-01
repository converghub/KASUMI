import horizon_start
import free_grid

/-! An upper triangular launch with two successive nonlinear shears.
The second shear changes the argument of the first. The launch does
not satisfy the old drift identity even at zero dilation rate. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon.Shear
open Coupled Set

def v (c : ℝ) (x : Vec) : Vec := c • x + ![Grid.g (x 1),Grid.g (x 2),0]

theorem components (c : ℝ) :
    v c = fun x => c • x + Pi.single 0 (Grid.g (x 1)) + Pi.single 1 (Grid.g (x 2)) := by
  funext x i
  fin_cases i <;> simp [v,Pi.single_apply]

theorem smooth (c : ℝ) : ContDiff ℝ 1 (v c) := by
  let p (i : Axis) : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) i
  rw [components]
  exact ((contDiff_id.const_smul c).add
    ((p 0).contDiff.comp (Grid.g_smooth.comp (contDiff_apply ℝ ℝ 1)))).add
    ((p 1).contDiff.comp (Grid.g_smooth.comp (contDiff_apply ℝ ℝ 2)))

theorem gradient (c : ℝ) (x : Vec) :
    spatial (v c) x = ![![c,2 * max (x 1) 0,0],![0,c,2 * max (x 2) 0],![0,0,c]] := by
  let p (i : Axis) : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) i
  have h (i j : Axis) := (p i).hasFDerivAt.comp x
    ((Grid.ramp_rate (x j)).comp_hasFDerivAt x (hasFDerivAt_apply j x))
  have hF := ((((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).add (h 0 1)).add (h 1 2)).fderiv
  have hD := (congrArg (fun u : Vec → Vec => fderiv ℝ u x) (components c)).trans hF
  funext i j
  unfold spatial
  rw [hD]
  fin_cases i <;> fin_cases j <;> simp [p,Pi.single_apply]

theorem data {b : Body} (hs : ∀ x ∈ closure b.solid, x 1 < 0 ∧ x 2 < 0) (c : ℝ) :
    Data b c (v c) := by
  refine ⟨smooth c,?_,?_⟩
  · have h (x : Vec) : Spectrum (spatial (v c) x) c := by
      rw [gradient]
      exact spectrum_triangular _ _ _ _
    simp [h]
  · have h : IsOpen {x : Vec | x 1 < 0 ∧ x 2 < 0} :=
      (isOpen_lt (continuous_apply 1) continuous_const).inter
        (isOpen_lt (continuous_apply 2) continuous_const)
    refine Subset.trans (show closure b.solid ⊆ {x : Vec | x 1 < 0 ∧ x 2 < 0}
      from fun x hx => hs x hx) (interior_maximal ?_ h)
    rintro x ⟨h₁,h₂⟩
    change spatial (v c) x = c • eye
    rw [gradient,max_eq_right h₁.le,max_eq_right h₂.le]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [eye]

theorem position (c t : ℝ) (x : Vec) :
    (coast (v c)).pos t x = dilation c t • x + t • ![Grid.g (x 1),Grid.g (x 2),0] := by
  simp only [coast,v,dilation,add_smul,smul_add,smul_smul,one_smul,mul_comm c t,add_assoc]

theorem injective {c t : ℝ} (hp : 0 < dilation c t) :
    Function.Injective ((coast (v c)).pos t) := by
  intro x y he
  rw [position,position] at he
  have h₂ : x 2 = y 2 := by
    apply mul_left_cancel₀ hp.ne'
    simpa using congrFun he 2
  have h₁ : x 1 = y 1 := by
    apply mul_left_cancel₀ hp.ne'
    simpa [h₂] using congrFun he 1
  have h₀ : x 0 = y 0 := by
    apply mul_left_cancel₀ hp.ne'
    simpa [h₁] using congrFun he 0
  funext i
  fin_cases i <;> assumption

theorem separated (b : Body) {c T : ℝ} (hp : 0 < dilation c T) : Separated (v c) b T :=
  separated_iff.mpr fun _ ht => (injective (positive_before hp ht)).injOn

theorem not_shift : ∃ x : Vec, v 0 (x + v 0 x) ≠ v 0 x := by
  refine ⟨![0,0,1],?_⟩
  intro he
  have h := congrFun he 0
  norm_num [v,Grid.g] at h
  exact not_le.mpr one_pos (show (1:ℝ) ≤ 0 from h)

theorem no_launch (c : ℝ) (d : Drift) : d.launch c ≠ v c := by
  intro he
  have hd : d.U = v 0 := by
    funext x
    have hx := congrFun he x
    rw [v,zero_smul,zero_add]
    exact add_left_cancel (a := c • x) hx
  obtain ⟨x,hx⟩ := not_shift
  exact hx (by simpa [hd] using d.shift x 1)

end Kasumi.FreeBoundary.Horizon.Shear
end
#print axioms Kasumi.FreeBoundary.Horizon.Shear.components
#print axioms Kasumi.FreeBoundary.Horizon.Shear.smooth
#print axioms Kasumi.FreeBoundary.Horizon.Shear.gradient
#print axioms Kasumi.FreeBoundary.Horizon.Shear.data
#print axioms Kasumi.FreeBoundary.Horizon.Shear.position
#print axioms Kasumi.FreeBoundary.Horizon.Shear.injective
#print axioms Kasumi.FreeBoundary.Horizon.Shear.separated
#print axioms Kasumi.FreeBoundary.Horizon.Shear.not_shift
#print axioms Kasumi.FreeBoundary.Horizon.Shear.no_launch
