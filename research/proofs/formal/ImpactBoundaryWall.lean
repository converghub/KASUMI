import ImpactBoundaryTrace

/-! The caloric current at any distance from the central lip.
Each stream carries its own drag and shear heat. The intercept is the
slip share. In a liquid expansion only drag remains. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

/-- The distance r is measured from the lip, on either strip. -/
def height (b : Bool) (r : ℝ) := if b then r else 1-r

theorem height_mem (b : Bool) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    height b r ∈ Set.Icc (0:ℝ) 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  exact hr

theorem row_transverse (R : Row) (z p : X) (ht : z 0 = p 0) (hx : z 1 = p 1) :
    R.atPoint z = R.atPoint p := by
  induction R with
  | cell => rfl
  | join L R c q hl hr => simp only [Row.atPoint,ht,hx,hl,hr]

def parallelBody (B : Body) :=
  (∀ z, B.v z 1 = 0) ∧ (∀ z, B.q z 1 = 0) ∧ Solution.EndPeriodic (thermal B 3)

theorem track_parallel (A : Incident) (k : Load) (f : ℝ → ℝ) (x t : ℝ) (l r : Line)
    (z : X) : parallelBody ((A.track k f x t l r).atPoint z) := by
  rw [Incident.track]
  split
  · exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  simp only [Incident.packet,Incident.middle,Row.atPoint]
  split_ifs <;> exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem reference_parallel (z : X) : parallelBody (w.field z) := by
  simp only [Window.field,Window.before,Window.during,Window.after,Window.solid,Row.atPoint]
  split_ifs <;> first
    | exact track_parallel _ _ _ _ _ _ _ _
    | exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem field_transverse (z p : X) (ht : z 0 = p 0) (hx : z 1 = p 1) :
    Solution.field d w b i z = Solution.field d w b i p := by
  simp only [Solution.field,ite_apply,Release.field,Film.field,ht,row_transverse _ z p ht hx]

theorem tangent_periodic (z : X) (hz : z ∈ w.box) :
    Solution.EndPeriodic (thermal (Solution.field d w b i z) 3) := by
  have hk := Solution.classification d w b i z hz
  rw [Solution.kind] at hk
  cases hm : S.material z with
  | gas =>
    rw [hm] at hk
    rw [hk]
    exact (reference_parallel w z).2.2
  | solid =>
    rw [hm] at hk
    rw [hk]
    exact fun _ _ _ => rfl
  | liquid =>
    rw [hm] at hk
    rcases hk with ⟨_,_,_,he⟩ | ⟨he,_,_⟩ <;> rw [he] <;> exact fun _ _ _ => rfl

/-- Signed away from the central seam. -/
def normalFlux (r : ℝ) (z : X) :=
  let p := project true (height b r) z
  sign b * thermal (Solution.field d w b i p) 2 p

theorem normal_law (r : ℝ) (z : X) (hz : z ∈ w.box) :
    normalFlux d w b i r z =
      r * (Solution.materialMass d w b i .liquid 0 z * drift d (z 0)^2 +
        Solution.shearingMass d w b i z * fluidRate d) +
      Solution.shearingMass d w b i z * jointRate d := by
  let p := project true (height b r) z
  have he := field_transverse d w b i p z rfl rfl
  have hk := Solution.classification d w b i z hz
  change sign b * thermal (Solution.field d w b i p) 2 p = _
  have ht (A : Body) : thermal A 2 p = A.ρ p * A.v p 1 * A.e p + A.q p 1 := rfl
  rw [he,ht,Solution.shearingMass]
  simp only [Solution.materialMass,Solution.kind] at hk ⊢
  cases hm : S.material z with
  | gas =>
    rw [hm] at hk
    have h := reference_parallel w z
    rw [hk]
    change sign b * ((w.field z).ρ p * (w.field z).v p 1 * (w.field z).e p +
      (w.field z).q p 1) = _
    simp [h.1,h.2.1]
  | solid =>
    rw [hm] at hk
    rw [hk]
    simp [thermal,mass,plate,axial]
  | liquid =>
    rw [hm] at hk
    rcases hk with ⟨a,u,_,h⟩ | ⟨h,_,_⟩
    · rw [h]
      cases b <;> simp [thermal,mass,wet,axial,p,project,height,y,fluidFlux,sign,
        (mul_pos d.viscosity a.density).ne'] <;> ring
    rw [h]
    cases b <;> simp [thermal,mass,Release.branch,Fan.body,axial,p,project,height,y,sign,
      Fan.xi] <;> ring

theorem normal_heating (h : S.Oriented) (r : ℝ) (z : X) (hz : z ∈ w.box) :
    normalFlux d w b i r z =
      r * (Solution.phaseHeating (Solution.pair d w b z) i z +
        Solution.viscousHeating (Solution.pair d w b z) i false z) +
      Solution.shearingMass d w b i z * jointRate d := by
  rw [normal_law d w b i r z hz,Solution.liquid_drag_mass d w b i z hz,
    (Solution.phase_viscosity_mass d w b i z h hz).1]

theorem normal_reading (h : S.Oriented) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    {ψ : Scalar} (hp : Continuous ψ) :
    sign b * faceReading d w b i true (height b r) ψ =
      ∫ z in w.box, ψ (project true (height b r) z) * normalFlux d w b i r z := by
  rw [←(trace_reading true d w b i h (height_mem b hr) hp).2,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [normalFlux,traceTest,slot,if_true,test,
    field_transverse d w b i (project true (height b r) z) z rfl rfl,mul_left_comm]

theorem tangent_cancel (h : S.Oriented) {ψ : Scalar} (hp : Continuous ψ)
    (hz : Solution.EndPeriodic ψ) :
    faceReading d w b i false 1 ψ = faceReading d w b i false 0 ψ := by
  rw [←(trace_reading false d w b i h ⟨zero_le_one,le_rfl⟩ hp).2,
    ←(trace_reading false d w b i h ⟨le_rfl,zero_le_one⟩ hp).2]
  apply integral_congr_ae
  filter_upwards [Second.box_ae w] with z hv
  exact congrArg₂ (· * ·) (hz (z 0) (z 1) (z 2))
    (tangent_periodic d w b i z hv (z 0) (z 1) (z 2))

theorem normal_marginal (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    sign b * faceReading d w b i true (height b r) (Solution.timeTest f b) =
      r * (Solution.weightedDrag d w f + Solution.weightedExposure w f * fluidRate d) +
        Solution.weightedExposure w f * jointRate d := by
  have hm := Solution.moment_add w (Solution.phase_drag_time d w b i h hf)
    (Solution.phase_liquid_time d w b i h hf)
  obtain ⟨hi,hs⟩ := Solution.shearing_marginal d w b i h hf
  change _ = Solution.weightedExposure w f at hs
  rw [normal_reading d w b i h hr (ψ := Solution.timeTest f b) (hf.comp (continuous_apply 0)),←hm.2,←hs,
    ←integral_const_mul,←integral_mul_const,←integral_add (hm.1.const_mul r) (hi.mul_const _)]
  apply integral_congr_ae
  filter_upwards [Second.box_ae w] with z hz
  rw [normal_heating d w b i h r z hz]
  change f (z 0) * _ = _
  ring

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.height_mem
#print axioms Kasumi.Impact.Boundary.row_transverse
#print axioms Kasumi.Impact.Boundary.track_parallel
#print axioms Kasumi.Impact.Boundary.reference_parallel
#print axioms Kasumi.Impact.Boundary.field_transverse
#print axioms Kasumi.Impact.Boundary.tangent_periodic
#print axioms Kasumi.Impact.Boundary.normal_law
#print axioms Kasumi.Impact.Boundary.normal_heating
#print axioms Kasumi.Impact.Boundary.normal_reading
#print axioms Kasumi.Impact.Boundary.tangent_cancel
#print axioms Kasumi.Impact.Boundary.normal_marginal
