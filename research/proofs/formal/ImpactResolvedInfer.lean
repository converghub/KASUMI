import ImpactResolvedVariation
import ImpactResolvedBox

/-! A mathematical inverse from the mesh alone and the solid isentropes
when the pressure sums vary on the observed fronts of each active phase.
A slope is selected from equations on the actual visible portions of the
mesh. No fluid temperature law is used. Selection is noncomputable and
the result makes no claim about stability under noise. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled Flow Control Set
open StiffPhase (EOS)
open Interface (Caloric)

variable {I : Type} {p : Mesh I} {U : Set X} {i : I}
  {g : I → EOS} {v : I → Caloric} {J : Loads I}

def FitsSlope (p : Mesh I) (U : Set X) (i : I) (γ : ℝ) : Prop :=
  ∃ c : ℝ, OnEdges (fun e => Active i e →
    measuredSecant i e = γ * pressureSum i e + c) p U

def inferredExponent (p : Mesh I) (U : Set X) (i : I) :=
  Classical.epsilon (FitsSlope p U i)

def inferredModel (p : Mesh I) (U : Set X) (v : I → Caloric) (i : I) : Model :=
  ⟨.exponent (inferredExponent p U i),v i⟩

def inferredLoads (p : Mesh I) (U : Set X) (v : I → Caloric) :=
  decode (inferredModel p U v)

theorem physical_slope (h : OnEdges (Labelled (materials g v) J) p U) (i : I) :
    FitsSlope p U i (g i).γ := by
  refine ⟨(g i).γ * (2 * (g i).pInf),edges_mono h ?_⟩
  intro e he ha
  rw [(active_values ha he).1,mul_add]

theorem inferred_exponent (hv : Varied p U i)
    (h : OnEdges (Labelled (materials g v) J) p U) :
    inferredExponent p U i = (g i).γ := by
  obtain ⟨c,hc⟩ : FitsSlope p U i (inferredExponent p U i) :=
    Classical.epsilon_spec ⟨_,physical_slope h i⟩
  obtain ⟨e,f,he,hf,hd,_,_,⟨ha,hs⟩,⟨hb,ht⟩⟩ := two_events hv (edges_and h hc)
  rw [←two_points he hf hd ha hb,twoPointExponent,eq_div_iff (sub_ne_zero.mpr hd),
    hs he,ht hf]
  ring

variable [Fintype I]

theorem inferred_exact (hv : SufficientJumps p U)
    (h : OnEdges (Labelled (materials g v) J) p U) :
    OnEdges (fun e => inferredLoads p U v e = J e) p U := by
  let M := inferredModel p U v
  let N := materials g v
  let P (i : I) (e : Face I) := decode M e i = decode N e i
  have he (i : I) : OnEdges (P i) p U := by
    rcases hv i with hn|hm
    · exact edges_mono hn fun _ hr => inactive_recovery (M:=M) (N:=N) rfl hr
    refine edges_mono h ?_
    intro e hh
    by_cases ha : Active i e
    · apply offset_recovery (M:=M) (N:=N) (i:=i) rfl
      change readOffset (.exponent (inferredExponent p U i)) _ _ _ = (g i).pInf
      rw [inferred_exponent hm h]
      exact (active_values ha hh).2.1
    exact inactive_recovery (M:=M) (N:=N) rfl ha
  exact edges_mono (edges_and (edges_all (P:=P) he) (edges_exact h))
    fun _ hh => (funext hh.1).trans hh.2

theorem inferred_readings (hv : SufficientJumps p U)
    (h : OnEdges (Labelled (materials g v) J) p U)
    {φ : Scalar} (hs : Function.support φ ⊆ U) :
    heats p (inferredLoads p U v) φ = heats p J φ ∧
    work p (inferredLoads p U v) φ = work p J φ :=
  readings_agree (inferred_exact hv h) hs

theorem inferred_slab (hv : SufficientJumps p U)
    (h : OnEdges (Labelled (materials g v) J) p U) (hm : MeasurableHeat p J)
    {ws : List Wall} {a b : ℝ} (hs : cell (slab a b ws) ⊆ U)
    (hk : IsCompact (closure (cell (slab a b ws)))) :
    IntegrableReadings p (inferredLoads p U v) (unit (slab a b ws)) ∧
    ledger p (inferredLoads p U v) ws a b = ledger p J ws a b := by
  refine ⟨integrable_agree (inferred_exact hv h) hm (unit_support.trans hs)
    (unit_nice _) (unit_compact hk),?_⟩
  obtain ⟨he,hw⟩ := inferred_readings hv h (unit_support.trans hs)
  simp only [ledger,he,hw]

theorem single_jump_insufficient : ¬ SufficientJumps sampleMesh sampleCell := by
  intro hv
  let v : Unit → Caloric := fun _ => ⟨fun _ s => s,fun _ _ => strictMono_id⟩
  have hc : OnEdges (Labelled (materials (fun _ => cubic) v) (sampleLoads cubic))
      sampleMesh sampleCell := sample_label cubic_energy (v ()) sampleCell
  have hq : OnEdges (Labelled (materials (fun _ => quadratic) v) (sampleLoads quadratic))
      sampleMesh sampleCell := sample_label quadratic_energy (v ()) sampleCell
  have he : report cubic = report quadratic :=
    self_calibrated_ledger hv hc hq (Subset.refl _)
  have hf := congrArg Balance.Ledger.front he
  rw [(report_entries cubic).1,(report_entries quadratic).1,pair_ambiguity.1,
    pair_ambiguity.2.1] at hf
  norm_num at hf

theorem no_universal_front :
    ¬ ∃ F : Mesh Unit → ℝ, ∀ (p : Mesh Unit) (J : Loads Unit),
      SmoothFlux p → CoupledLaw p J sampleCell → MeasurableHeat p J →
      F p = (ledger p J sampleWalls 0 1).front := by
  rintro ⟨F,h⟩
  have ht (G : EOS) (hG : SameEnergy G) : F sampleMesh = (pairRates G).shock :=
    (h _ _ sample_smooth (sample_system hG _) (sample_regular G)).trans (report_entries G).1
  have hf := (ht cubic cubic_energy).symm.trans (ht quadratic quadratic_energy)
  rw [pair_ambiguity.1,pair_ambiguity.2.1] at hf
  norm_num at hf

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.physical_slope
#print axioms Kasumi.Impact.Atlas.Resolved.inferred_exponent
#print axioms Kasumi.Impact.Atlas.Resolved.inferred_exact
#print axioms Kasumi.Impact.Atlas.Resolved.inferred_readings
#print axioms Kasumi.Impact.Atlas.Resolved.inferred_slab
#print axioms Kasumi.Impact.Atlas.Resolved.single_jump_insufficient
#print axioms Kasumi.Impact.Atlas.Resolved.no_universal_front
