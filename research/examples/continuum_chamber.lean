import exchange
import validation

/-! Full continuum residuals in a three-phase chamber. The parameter names
a candidate profile, which need not solve the energy equations. The trace
constraint is imposed on the candidate class, not on the interior rows. -/

noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Validation MeasureTheory

variable {B : Type} (F : Law) (u : B → Profile) {x : B}

def problem : Problem B Unit Empty Axis Empty where
  field x := install F (u x)
  sites _ := ⟨fun _ => box, ∅⟩
  extra _ := 0

theorem domain (hc : ContDiff ℝ 1 (u x)) :
    Domain ((problem F u).field x) ((problem F u).sites x) where
  geometry := variation
  cover := by
    filter_upwards [ae_restrict_mem box_closed.measurableSet] with z hz
    exact ⟨(), hz, fun _ _ => rfl⟩
  regular := install_regular F hc
  bulk_full _ := ae_restrict_mem box_closed.measurableSet
  sheet_full := Filter.Eventually.of_forall fun s => Empty.elim s
  bulk _ z _ i := ⟨{
    potential := differentiableAt_const _
    velocity _ := differentiableAt_const _
    deform _ _ := differentiableAt_const _
    m k := differentiableAt_const ((material (u x) i).mass k z)
    p j k := differentiableAt_const ((material (u x) i).momentum j k z)
    u k := (material_thermal hc i k).differentiable le_rfl z }, one_pos⟩
  face s := Empty.elim s

/-- The three energy rows and the net exchange row are the only potentially
nonzero rows, even away from the zero set of the residual. -/
theorem bulk_formula (hc : ContDiff ℝ 1 (u x)) (z : X) (r : BulkRow Axis) :
    bulkValue ((problem F u).field x) () z r =
      match r with
      | .energy i => derivative (u x) z i - F z (u x z) i
      | .exchange => ∑ i, F z (u x z) i
      | _ => 0 := by
  cases r with
  | mass i => exact (mechanical_rows F (u x) z i).1
  | momentum i j => exact sub_eq_zero.mpr ((mechanical_rows F (u x) z i).2.1 j)
  | energy i => exact congrArg (· - F z (u x z) i) (energy_rate F hc z i)
  | piola i a => exact (mechanical_rows F (u x) z i).2.2.1 a
  | evolution i j a => exact (mechanical_rows F (u x) z i).2.2.2 j a
  | viscosity i => exact min_eq_right (lift_viscous 0 () z i).ge
  | reaction i j k => simp [bulkValue,problem,install,lift]
  | dissipate i j => simp [bulkValue,problem,install,lift,workAt]
  | exchange => rfl

theorem residual_energy (hc : ContDiff ℝ 1 (u x)) {z : X} (hz : z ∈ box) (i : Axis) :
    (problem F u).residual x (.inl (.body () z (.energy i))) =
      derivative (u x) z i - F z (u x z) i :=
  (rows_body ((problem F u).field x) (s := (problem F u).sites x)
    (c := ()) (x := z) hz (.energy i)).trans (bulk_formula F u hc z (.energy i))

theorem residual_zero_iff (hb : Balanced F) (hc : ContDiff ℝ 1 (u x)) :
    (problem F u).residual x = 0 ↔ ExactRate F (u x) := by
  constructor
  · intro hr z hz i
    exact sub_eq_zero.mp ((residual_energy F u hc hz i).symm.trans
      (congrFun hr (.inl (.body () z (.energy i)))))
  intro hd
  refine split_residual.mpr ⟨(rows_iff _ _).mpr ⟨?_,fun s => Empty.elim s⟩,rfl⟩
  rintro ⟨⟩ z hz r
  rw [bulk_formula F u hc z r]
  cases r with
  | energy i => exact sub_eq_zero.mpr (hd z hz i)
  | exchange => exact hb z hz (u x z)
  | _ => rfl

theorem visible (hf : Continuous (fun z : X × Vec => F z.1 z.2))
    (hc : ContDiff ℝ 1 (u x)) :
    Visible ((problem F u).field x) ((problem F u).sites x) where
  bulk _ r := by
    apply detect_cell _ box_dense
    apply Continuous.continuousOn
    have hF : Continuous (fun z => F z (u x z)) :=
      hf.comp (continuous_id.prodMk hc.continuous)
    simp_rw [bulk_formula F u hc]
    cases r with
    | energy i => exact (dx_cont (contDiff_pi.mp hc i) 0).sub ((continuous_apply i).comp hF)
    | exchange => exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp hF
    | _ => exact continuous_const
  sheet _ _ _ s := Empty.elim s

theorem residual_continuous [TopologicalSpace B] (hb : Balanced F)
    (hf : Continuous (fun z : X × Vec => F z.1 z.2))
    (hc : ∀ x, ContDiff ℝ 1 (u x))
    (hu : ∀ z ∈ box, Continuous (fun x => u x z))
    (hd : ∀ z ∈ box, Continuous (fun x => derivative (u x) z))
    (i : Row Unit Empty Axis ⊕ Empty) :
    Continuous (fun x => (problem F u).residual x i) := by
  rcases i with (⟨⟨⟩,z,r⟩|⟨s,_,_⟩)|s
  · change Continuous fun x => rows ((problem F u).field x) ((problem F u).sites x) (.body () z r)
    by_cases hz : z ∈ box
    · have hr (x : B) := (rows_body ((problem F u).field x)
        (s := (problem F u).sites x) (c := ()) (x := z) hz r).trans (bulk_formula F u (hc x) z r)
      simp_rw [hr]
      cases r with
      | energy i =>
        have hF : Continuous (fun x => F z (u x z)) :=
          hf.comp (continuous_const.prodMk (hu z hz))
        exact ((continuous_apply i).comp (hd z hz)).sub ((continuous_apply i).comp hF)
      | exchange => simp_rw [hb z hz]; exact continuous_const
      | _ => exact continuous_const
    · have hr (x : B) := rows_body_off ((problem F u).field x)
        (s := (problem F u).sites x) (c := ()) (x := z) hz r
      simp_rw [hr]
      exact continuous_const
  · exact Empty.elim s
  · exact Empty.elim s

theorem prescribed (ht : Trace (u x)) (he : (problem F u).Exact x) :
    Prescribed F fixedData fixedData ((problem F u).field x) := by
  refine ⟨⟨he.1,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ _ => rfl⟩,fun z hz h => ht z hz (.inl h),fun z hz h => ht z hz (.inr h)⟩

end Kasumi.Continuum.Chamber
end

#print axioms Kasumi.Continuum.Chamber.domain
#print axioms Kasumi.Continuum.Chamber.bulk_formula
#print axioms Kasumi.Continuum.Chamber.residual_energy
#print axioms Kasumi.Continuum.Chamber.residual_zero_iff
#print axioms Kasumi.Continuum.Chamber.visible
#print axioms Kasumi.Continuum.Chamber.residual_continuous
#print axioms Kasumi.Continuum.Chamber.prescribed
