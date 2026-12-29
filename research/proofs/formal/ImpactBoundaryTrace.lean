import ImpactTracerHeat

/-! Projection of a transverse face of a moving cell through the unit strip.
The volume representation retains the face test and the true trace of the
current. It remains valid at a collapsed vertex and for a zero-width cell. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

/-- The two transverse coordinates are the strip normal and its tangent. -/
def slot (normal : Bool) : Slot := if normal then 2 else 3

def project (normal : Bool) (v : ℝ) (z : X) : X :=
  if normal then ![z 0,z 1,v,z 3] else ![z 0,z 1,z 2,v]

def traceTest (normal : Bool) (v : ℝ) (ψ : Scalar) (B : Body) : Scalar :=
  fun z => test ψ (thermal B) (slot normal) (project normal v z)

variable (n : Bool) {v : ℝ} {a e : ℝ} {l r : Line} {B : Body} {ψ : Scalar}

theorem project_continuous (v : ℝ) : Continuous (project n v) := by
  cases n <;> apply continuous_pi <;> intro i <;> fin_cases i <;>
    first | exact continuous_apply 0 | exact continuous_apply 1 | exact continuous_apply 2
          | exact continuous_apply 3 | exact continuous_const

theorem project_maps (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Set.MapsTo (project n v) (reference a e) (reference a e) := by
  intro z hz
  obtain ⟨ht,hx,hy,hs⟩ := (reference_iff z).mp hz
  apply (reference_iff _).mpr
  cases n
  · exact ⟨ht,hx,hy,hv⟩
  exact ⟨ht,hx,hv,hs⟩

theorem side_volume (v : ℝ) (ho : Ordered a e l r) (C : Current) :
    side a e l r C (slot n) v =
      bulk a e l r (fun z => C (slot n) (project n v z)) := by
  let E : ℝ × Vec ≃ᵐ X :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (slot n)).symm
  have hp : MeasurePreserving E :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (slot n)).symm _
  have hs : E ⁻¹' reference a e = Set.Icc (0:ℝ) 1 ×ˢ footprint a e := by
    ext p
    rw [Set.mem_preimage,reference_iff,Set.mem_prod,footprint_iff]
    cases n
    · exact ⟨fun h => ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.2.1,h.2.2.1,h.2.2.2,h.1⟩⟩
    exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.2.1,h.2.2.1,h.1,h.2.2.2⟩⟩
  rw [←Apex.weighted_eq_bulk ho,Apex.weighted,←hp.setIntegral_preimage_emb E.measurableEmbedding,
    hs,Measure.volume_eq_prod,←Measure.prod_restrict]
  let g := fun y : Vec => width l r (y 0) *
    C (slot n) (Wedge.chart l r ((slot n).insertNth v y))
  have hg (p : ℝ × Vec) : width l r (E p 0) *
      C (slot n) (project n v (Wedge.chart l r (E p))) = g p.2 := by
    cases n <;> rfl
  simp_rw [hg]
  rw [integral_fun_snd]
  simp [Measure.real,side,g]

theorem trace_integrable (hv : v ∈ Set.Icc (0:ℝ) 1) (ho : Ordered a e l r)
    {F : Current} (hr : Apex.Regular a e l r (thermal B) F) (hp : Continuous ψ) :
    IntegrableOn (traceTest n v ψ B) (region a e l r) volume := by
  have hc : ContinuousOn (F (slot n)) (reference a e) :=
    fun _ hz => (hr.extend _ _ hz).continuousAt.continuousWithinAt
  have hi := (Apex.width_cont l r).continuousOn.mul
    ((hp.comp ((Apex.chart_smooth l r).continuous.comp (project_continuous n v))).continuousOn.mul
      (hc.comp (project_continuous n v).continuousOn (project_maps n hv)))
  apply (Apex.integrable_iff ho _).mp
  refine Integrable.congr (hi.integrableOn_compact isCompact_Icc) ?_
  filter_upwards [Apex.ae_reference a e] with z hz
  have ht : a < project n v z 0 := by cases n <;> exact hz.2
  simp only [Function.comp_apply,hr.agree _ _ ht]
  cases n <;> rfl

/-- All the selected cells have an ordered chart. This property alone
suffices for projection of a face integral through the strip. -/
def orderedCells (a e : ℝ) : Row → Prop
  | .cell l r _ => Ordered a e l r
  | .join L R _ _ => orderedCells a e L ∧ orderedCells a e R

theorem row_cells {R : Row} (h : R.valid a e) : orderedCells a e R := by
  induction R with
  | cell => exact Panel.ordered h
  | join L R c q hl hr => exact ⟨hl h.1,hr h.2.1⟩

theorem sheet_cells {d : Setup} {T : Ribbon} (b i : Bool) (h : Valid d a e T) :
    orderedCells a e (sheet d b i T) := by
  induction T with
  | gas => exact row_cells h.1
  | liquid => exact h
  | solid => exact h.1
  | join L R c q hl hr => exact ⟨hl h.1,hr h.2.1⟩

def rowSide (n : Bool) (v : ℝ) (ψ : Scalar) (a e : ℝ) (R : Row) :=
  R.volume fun l r B => side a e l r (test ψ (thermal B)) (slot n) v

theorem row_side_volume (v : ℝ) (ψ : Scalar) {R : Row} (h : orderedCells a e R) :
    rowSide n v ψ a e R = R.addUp (traceTest n v ψ) a e := by
  induction R with
  | cell l r B => exact side_volume n v h (test ψ (thermal B))
  | join L R c q hl hr => exact congrArg₂ (· + ·) (hl h.1) (hr h.2)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem last_cells (h : S.Oriented) : orderedCells S.arrive w.finish (Solution.lastRow d w b i) := by
  rw [Solution.lastRow]
  split
  · rename_i hn
    exact ⟨⟨sheet_cells b i (Release.before_valid d w hn),Release.fan_ordered w hn⟩,
      sheet_cells b i (Release.ahead_valid d w h)⟩
  exact sheet_cells b i (coupled_valid d w h (le_of_not_gt (by assumption)))

def faceReading (n : Bool) (v : ℝ) (ψ : Scalar) :=
  Solution.rowSum d w b i (rowSide n v ψ)

theorem trace_reading (h : S.Oriented) (hv : v ∈ Set.Icc (0:ℝ) 1) (hp : Continuous ψ) :
    IntegrableOn (fun z => traceTest n v ψ (Solution.field d w b i z) z) w.box volume ∧
    (∫ z in w.box, traceTest n v ψ (Solution.field d w b i z) z) = faceReading d w b i n v ψ := by
  have hl : LocalIntegral (traceTest n v ψ) := by
    intro a e l r B p
    obtain ⟨_,hr⟩ := p.regular .caloric
    exact trace_integrable n hv p.ordered hr hp
  have hs : SmoothIntegral (traceTest n v ψ) :=
    fun ho hr _ => trace_integrable n hv ho (regular_chart hr .caloric) hp
  have hm (hn : Release.Expanding S) :
      IntegrableOn (traceTest n v ψ ((Release.fanPair d b S).phase i)) (Release.fanRegion w)
        volume := by
    rw [Release.fanRegion,(Release.positions hn).1,(Release.positions hn).2]
    exact trace_integrable n hv
      (Release.widening S.water.post S.water.v S.depth S.arrive (S.water.range S.load) hn)
      (Release.regular d S.water.post S.water.v S.depth S.arrive b i
        (S.water.range S.load) hn .caloric) hp
  rw [faceReading,Solution.rowSum,row_side_volume n _ _ (sheet_cells b i (waiting_valid d w)),
    row_side_volume n _ _ (sheet_cells b i (crossing_valid d w)),
    row_side_volume n _ _ (last_cells d w b i h)]
  exact Solution.stream_integral d w b i h hl hs hm

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.project_continuous
#print axioms Kasumi.Impact.Boundary.project_maps
#print axioms Kasumi.Impact.Boundary.side_volume
#print axioms Kasumi.Impact.Boundary.trace_integrable
#print axioms Kasumi.Impact.Boundary.row_cells
#print axioms Kasumi.Impact.Boundary.sheet_cells
#print axioms Kasumi.Impact.Boundary.row_side_volume
#print axioms Kasumi.Impact.Boundary.last_cells
#print axioms Kasumi.Impact.Boundary.trace_reading
