import ImpactBoundaryWall

/-! Exact decomposition of the measured exterior caloric current.
The upstream face carries advected internal energy. The unloaded
downstream face carries none. Both end faces are retained for tests
with unequal end traces. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def supply (S : Stack) := S.gas.v * energyDensity S.gas.post

theorem incident_current (S : Stack) (z : X) :
    through (thermal S.incident) 0 z = supply S := by
  change S.gas.post.ρ * S.gas.v * internal S.gas.post + 0 - 0 * _ = _
  unfold supply energyDensity
  ring

theorem plate_current (S : Stack) (z : X) :
    through (thermal (plate d S.solid 0 b)) 0 z = 0 := by
  change _ * (0:ℝ) * _ + 0 - 0 * _ = _
  ring

theorem lateral_split (R : Row) (a e : ℝ) (ψ : Scalar) :
    exterior a e .caloric ψ b R =
      R.right a e .caloric ψ - R.left a e .caloric ψ +
      sign b * rowSide true (height b 1) ψ a e R +
      (rowSide false 1 ψ a e R - rowSide false 0 ψ a e R) := by
  rw [Film.exterior]
  simp only [add_assoc]
  apply congrArg (R.right a e .caloric ψ - R.left a e .caloric ψ + ·)
  induction R with
  | cell l r B =>
    cases b <;> simp only [Row.volume,rowSide,slot,height,if_true,if_false,
      Bool.false_eq_true,sub_self,Channel.flow]
  | join L R c q hl hr =>
    simp only [Row.volume,rowSide] at hl hr ⊢
    linear_combination hl + hr

theorem row_exterior (a e : ℝ) (R : Row) (ψ : Scalar)
    (hl : R.west = still w.left) (hr : R.east = still w.right)
    (hi : R.first = S.incident) (hu : R.last = plate d S.solid 0 b) :
    exterior a e .caloric ψ b R =
      -(span a e (still w.left) ψ * supply S) +
      sign b * rowSide true (height b 1) ψ a e R +
      (rowSide false 1 ψ a e R - rowSide false 0 ψ a e R) := by
  rw [lateral_split,Row.right,Row.left,hl,hr,hi,hu]
  simp only [Channel.flow,face,through_test,show (still w.left).s = 0 from rfl,
    show (still w.right).s = 0 from rfl,incident_current,plate_current,mul_zero,
    integral_zero,zero_sub,integral_mul_const,span]

def streamExterior (ψ : Scalar) :=
  Solution.rowSum d w b i (fun a e R => exterior a e .caloric ψ b R)

theorem stream_split {ψ : Scalar} (hp : Continuous ψ) :
    streamExterior d w b i ψ =
      -(span w.start w.finish (still w.left) ψ * supply S) +
      sign b * faceReading d w b i true (height b 1) ψ +
      (faceReading d w b i false 1 ψ - faceReading d w b i false 0 ψ) := by
  obtain ⟨l,r,l',r',_⟩ := sheet_ends d w b i
  obtain ⟨u,v⟩ := Solution.last_ends d w b i
  have hi : (Solution.lastRow d w b i).first = S.incident := by
    rw [Solution.lastRow]
    split <;> exact w.gas_ends.2.2.1
  have ht : (Solution.lastRow d w b i).last = plate d S.solid 0 b := by
    rw [Solution.lastRow]
    split <;> rfl
  rw [streamExterior,Solution.rowSum,row_exterior d w b _ _ _ _ l r rfl rfl,
    row_exterior d w b _ _ _ _ l' r' w.gas_ends.2.2.1 rfl,
    row_exterior d w b _ _ _ _ u v hi ht,
    span_add w.early.le (S.time_pos.trans w.late).le _ hp,
    span_add S.time_pos.le w.late.le _ hp]
  unfold faceReading Solution.rowSum
  ring

theorem stream_periodic (h : S.Oriented) {ψ : Scalar} (hp : Continuous ψ)
    (hz : Solution.EndPeriodic ψ) :
    streamExterior d w b i ψ =
      -(span w.start w.finish (still w.left) ψ * supply S) +
      ∫ z in w.box, ψ (project true (height b 1) z) * normalFlux d w b i 1 z := by
  rw [stream_split d w b i hp,tangent_cancel d w b i h hp hz,sub_self,add_zero,
    normal_reading d w b i h ⟨zero_le_one,le_rfl⟩ hp]

def outward (φ : Bool → Scalar) := four fun r k => streamExterior d w r k (φ r)

theorem outward_eq (φ : Bool → Scalar) :
    outward d w φ = if S.water.delta S.load < 0 then Release.boundary d w .caloric φ
      else Film.boundary d w .caloric φ := by
  simp only [outward,streamExterior,Solution.rowSum,Solution.lastRow]
  split <;> simp only [Release.boundary,boundary,timeline,Release.early,outside,four,both] <;>
    ring

theorem ledger_outward : (Solution.ledger d w).exterior = outward d w ones := by
  rw [Solution.ledger,outward_eq]
  split <;> rfl

def weightedOutward (f : ℝ → ℝ) :=
  -4 * (∫ t in w.start..w.finish, f t) * supply S +
  4 * Solution.weightedDrag d w f +
  4 * Solution.weightedExposure w f * fluidRate d +
  4 * Solution.weightedExposure w f * jointRate d

theorem outward_marginal (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    outward d w (Solution.timeTest f) = weightedOutward d w f := by
  have hp (r : Bool) : Continuous (Solution.timeTest f r) := hf.comp (continuous_apply 0)
  have hz (r : Bool) : Solution.EndPeriodic (Solution.timeTest f r) := fun _ _ _ => rfl
  have ht (r : Bool) : span w.start w.finish (still w.left) (Solution.timeTest f r) =
      ∫ t in w.start..w.finish, f t := Solution.span_moment (ordered_time w).le _ f
  have he (r k : Bool) := normal_marginal d w r k h hf (r := 1) ⟨zero_le_one,le_rfl⟩
  simp only [outward,four,both,fun r k => stream_split d w r k (hp r),
    fun r k => tangent_cancel d w r k h (hp r) (hz r),ht,he,weightedOutward]
  ring

theorem outward_heats (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    let q := Solution.heating d w (Solution.timeTest f)
    outward d w (Solution.timeTest f) =
      -4 * (∫ t in w.start..w.finish, f t) * supply S + q 1 + q 2 + q 4 := by
  dsimp only
  rw [outward_marginal d w h hf,Solution.heating_marginal d w h hf]
  simp only [weightedOutward,mul_assoc]
  rfl

def exteriorTotal :=
  -4 * elapsed w * S.gas.v * energyDensity S.gas.post + dragTotal d w +
    Solution.liquidTotal d w + Solution.slipTotal d w

theorem ledger_exterior (h : S.Oriented) :
    (Solution.ledger d w).exterior = exteriorTotal d w := by
  have he := outward_heats d w h (continuous_const (y := (1:ℝ)))
  change outward d w ones =
    -4 * (∫ _ in w.start..w.finish, (1:ℝ)) * supply S + Solution.heating d w ones 1 +
      Solution.heating d w ones 2 + Solution.heating d w ones 4 at he
  rw [ledger_outward,he,time_integral,Solution.totals d w h,Solution.entries d w h]
  simp only [exteriorTotal,supply,mul_assoc]
  rfl

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.incident_current
#print axioms Kasumi.Impact.Boundary.plate_current
#print axioms Kasumi.Impact.Boundary.lateral_split
#print axioms Kasumi.Impact.Boundary.row_exterior
#print axioms Kasumi.Impact.Boundary.stream_split
#print axioms Kasumi.Impact.Boundary.stream_periodic
#print axioms Kasumi.Impact.Boundary.outward_eq
#print axioms Kasumi.Impact.Boundary.ledger_outward
#print axioms Kasumi.Impact.Boundary.outward_marginal
#print axioms Kasumi.Impact.Boundary.outward_heats
#print axioms Kasumi.Impact.Boundary.ledger_exterior
