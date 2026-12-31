import ImpactBoundaryStorage
import ImpactCoarseActual
import ImpactBody

/-! Every exterior integral uses the selected field on the fixed box.
At zero padding the plate wave may hit the downstream face exactly at
the last instant. No condition on that single time trace is needed. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

theorem west_state {R : Row} {z : X} (hg : Coarse.Good (z 0) R)
    (hx : z 1 = pos R.west (z 0)) : R.atPoint z = R.first := by
  induction R with
  | cell => rfl
  | join L R c q hl _ =>
    rw [Coarse.Good] at hg
    change z 1 = pos L.west (z 0) at hx
    rw [Row.atPoint,if_pos (hx.le.trans (Coarse.good_order hg.1))]
    exact hl hg.1 hx

theorem side_integrable (n : Bool) {a e : ℝ} {l r : Line} (v : ℝ) (ho : Ordered a e l r)
    (C : Current)
    (hi : IntegrableOn (fun z => C (slot n) (project n v z)) (region a e l r) volume) :
    IntegrableOn (fun y => width l r (y 0) *
      C (slot n) (Wedge.chart l r ((slot n).insertNth v y))) (footprint a e) volume := by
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
  have ht := (hp.integrableOn_comp_preimage E.measurableEmbedding).mpr
    ((Apex.integrable_iff ho _).mpr hi)
  rw [hs,IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at ht
  let g := fun y : Vec => width l r (y 0) *
    C (slot n) (Wedge.chart l r ((slot n).insertNth v y))
  have hg : (fun z => width l r (z 0) *
      C (slot n) (project n v (Wedge.chart l r z))) ∘ E = fun p => g p.2 := by
    funext p
    cases n <;> rfl
  rw [hg] at ht
  simpa [Measure.real,g,IntegrableOn] using ht.integral_prod_right

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def current (ψ : Scalar) := test ψ (Solution.streamFlux d w b i .caloric)

theorem physical_side (n : Bool) (h : S.Oriented) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    {ψ : Scalar} (hp : Continuous ψ) :
    IntegrableOn (fun y => width (still w.left) (still w.right) (y 0) *
      current d w b i ψ (slot n)
        (Wedge.chart (still w.left) (still w.right) ((slot n).insertNth v y)))
      (footprint w.start w.finish) volume ∧
    side w.start w.finish (still w.left) (still w.right) (current d w b i ψ) (slot n) v =
      faceReading d w b i n v ψ := by
  have ho : Ordered w.start w.finish (still w.left) (still w.right) := by
    intro _ _
    rw [still_pos,still_pos]
    exact w.left_neg.le.trans (S.deep.le.trans w.right_gt.le)
  have hc : (fun z => current d w b i ψ (slot n) (project n v z)) =
      fun z => traceTest n v ψ (Solution.field d w b i z) z := by
    funext z
    simp only [current,test,Solution.streamFlux,Channel.flow,traceTest,
      field_transverse d w b i (project n v z) z (by cases n <;> rfl) (by cases n <;> rfl)]
  obtain ⟨hi,he⟩ := trace_reading n d w b i h hv hp
  rw [side_volume n v ho,bulk,hc]
  exact ⟨side_integrable n v ho _ (hc.symm ▸ hi),he⟩

theorem physical_west (h : S.Oriented) {ψ : Scalar} (hp : Continuous ψ) :
    IntegrableOn (fun y => through (current d w b i ψ) 0 (location (still w.left) y))
      (footprint w.start w.finish) volume ∧
    face w.start w.finish (still w.left) (current d w b i ψ) =
      span w.start w.finish (still w.left) ψ * supply S := by
  have he : (fun y => through (current d w b i ψ) 0 (location (still w.left) y)) =ᵐ[
      volume.restrict (footprint w.start w.finish)] fun y =>
      ψ (location (still w.left) y) * supply S := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (footprint w.start w.finish)
      from measurableSet_Icc)] with y hy
    have ho := Coarse.actual_good d w b i h ((footprint_iff y).mp hy).1
    have hw : (Coarse.row d w b i (y 0)).west = still w.left := by
      unfold Coarse.row terminalRow
      split_ifs
      · rfl
      all_goals exact w.gas_ends.1
    have hf : (Coarse.row d w b i (y 0)).first = S.incident := by
      unfold Coarse.row terminalRow
      split_ifs
      · rfl
      all_goals exact w.gas_ends.2.2.1
    let p := location (still w.left) y
    have hk : Solution.field d w b i p = S.incident :=
      (Coarse.row_field d w b i (y 0) ![pos (still w.left) (y 0),y 1,y 2]).trans
        ((west_state (z := p) ho (by rw [hw]; rfl)).trans hf)
    rw [current,through_test]
    change ψ p * through (thermal (Solution.field d w b i p)) 0 p = _
    rw [hk,incident_current]
  refine ⟨(((hp.comp (location_cont (still w.left))).integrableOn_Icc).mul_const
    (supply S)).congr he.symm,?_⟩
  rw [face,show (still w.left).s = 0 from rfl,integral_congr_ae he,integral_mul_const,span]

theorem physical_east (h : S.Oriented) (ψ : Scalar) :
    IntegrableOn (fun y => through (current d w b i ψ) 0 (location (still w.right) y))
      (footprint w.start w.finish) volume ∧
    face w.start w.finish (still w.right) (current d w b i ψ) = 0 := by
  have hn : ∀ᵐ y : Vec ∂volume, y 0 ≠ w.finish :=
    Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 0 w.finish
  have he : (fun y => through (current d w b i ψ) 0 (location (still w.right) y)) =ᵐ[
      volume.restrict (footprint w.start w.finish)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (footprint w.start w.finish)
      from measurableSet_Icc),ae_restrict_of_ae hn] with y hy hn
    obtain ⟨ht,hu,hv⟩ := (footprint_iff y).mp hy
    let p := location (still w.right) y
    have hx : p 1 = w.right := still_pos w.right (y 0)
    have hz : p ∈ w.box := by
      refine ⟨ht,?_,hu,hv⟩
      rw [hx,still_pos,still_pos]
      exact ⟨w.left_neg.le.trans (S.deep.le.trans w.right_gt.le),le_rfl⟩
    have hf : Solution.front S (p 0) < p 1 := by
      rw [hx,Solution.front]
      exact lt_of_lt_of_le (add_lt_add_left (mul_lt_mul_of_pos_left
        (sub_lt_sub_right (lt_of_le_of_ne ht.2 hn) _) S.solid.speed) _) w.final
    have hs : S.material p = .solid := by
      rw [Solution.right_solid,Solution.wall]
      rcases le_total (p 0) S.arrive with ha|ha
      · rw [max_eq_right (sub_nonpos.mpr ha),mul_zero,add_zero,hx]
        exact w.right_gt
      rw [max_eq_left (sub_nonneg.mpr ha)]
      exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right
        (le_of_lt h) (sub_nonneg.mpr ha)) _) hf
    rw [current,through_test]
    change ψ p * through (thermal (Solution.field d w b i p)) 0 p = _
    rw [Solution.body d w b i p hz hs,if_neg (not_le.mpr hf),plate_current,mul_zero]
  refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
  rw [face,show (still w.right).s = 0 from rfl,integral_congr_ae he,integral_zero]

def physicalExterior (ψ : Scalar) :=
  let C := current d w b i ψ
  let wall := side w.start w.finish (still w.left) (still w.right) C
  face w.start w.finish (still w.right) C - face w.start w.finish (still w.left) C +
    sign b * wall 2 (height b 1) + (wall 3 1 - wall 3 0)

theorem physical_exterior (h : S.Oriented) {ψ : Scalar} (hp : Continuous ψ) :
    physicalExterior d w b i ψ = streamExterior d w b i ψ := by
  rw [stream_split d w b i hp,physicalExterior]
  rw [(physical_east d w b i h ψ).2,(physical_west d w b i h hp).2,zero_sub]
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  exact congrArg₂ (· + ·)
    (congrArg (_ + sign b * ·) (physical_side d w b i true h (height_mem b h1) hp).2)
    (congrArg₂ (· - ·) (physical_side d w b i false h h1 hp).2
      (physical_side d w b i false h h0 hp).2)

def fluxTotal (φ : Bool → Scalar) := four fun r k => physicalExterior d w r k (φ r)

theorem flux_total (h : S.Oriented) {φ : Bool → Scalar} (hp : ∀ r, Continuous (φ r)) :
    fluxTotal d w φ = outward d w φ := by
  simp only [fluxTotal,outward,fun r k => physical_exterior d w r k h (hp r)]

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.west_state
#print axioms Kasumi.Impact.Boundary.side_integrable
#print axioms Kasumi.Impact.Boundary.physical_side
#print axioms Kasumi.Impact.Boundary.physical_west
#print axioms Kasumi.Impact.Boundary.physical_east
#print axioms Kasumi.Impact.Boundary.physical_exterior
#print axioms Kasumi.Impact.Boundary.flux_total
