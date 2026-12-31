import ImpactPopulationEstimate

/-! One control volume, with conservation and recovery of all allocations from a stopped history and a certified scalar instrument design. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control Film

variable (V : Region E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable (P : Protocol E) {N : Type} [Fintype N]
variable (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ)
variable {r s ε D : ℝ}

open CompareFV
variable {C F U A : Type*} [Fintype C] [Fintype F] [Fintype U] [Fintype A]
  {g : U → StiffPhase.EOS} {M : Scheme C F U A} {q : ℝ → FaceHeat.State C U A}
  {t : ℕ → ℝ} {v z : ℕ → FaceHeat.State C U A} {n : ℕ} {plan : FVTube.Plan C U A}

theorem coupled_in (hg : observable E G) :
    CoupledLaw E.p (loads E G) (cell (slab V.a V.b V.walls)) := by
  have hc := (governing hg.1).1
  exact ⟨hc.1.mono fun _ h x => h (V.scope x),edges_local hc.2 V.scope fun _ _ h => h⟩

theorem from_history {c : Index P → ℝ} (hc : rateOK P (capture V) c)
    (hg : observable E G) {e : N → ℝ} (he : ‖e‖ ≤ ε)
    (tr : Trial g M q t v z n V.a V.b)
    (checked : FVTube.Checked g M t n z plan)
    (hq : ∀ x ∈ Icc V.a V.b, plan.domain (q x)) (hv : ∀ i, i ≤ n → plan.domain (v i)) :
    let m := book V G
    let x := Balance.allocation M q t v z n V.a V.b m
    let T := flowTable V G (x 5) (x 6) (x 7)
    let D := increment z n - storage V
    let Y := estimate V P c D (readout P B G e) G
    let H := ε * charge B 0 c
    let data := FVTube.fromPath g M t n z plan
    let R := FVTube.semiError t n data
    let S := FVTube.beError M t n data
    Distribution E.p (loads E G) E.A ∧
    (∀ i k, net E.p (flux i k) (slab V.a V.b V.walls) (fun _ => 1) =
      account (source i k) (rhs (loads E G) i k) E.p (slabSensor V).φ) ∧
    Balance.Closed m ∧
    (∀ i : Fin 8, x i = T (i.castLE (by decide))) ∧
    (∑ i, x i) = Balance.reading z n m ∧
    x 5 = FaceHeat.internal (q V.b) - FaceHeat.internal (z 0) - storage V ∧
    x 6 = FaceHeat.internal (v n) - FaceHeat.internal (q V.b) ∧
    x 7 = FaceHeat.internal (z n) - FaceHeat.internal (v n) ∧
    (x 7 = CompareFV.defect M t z n ↔ FiveTerms.drift M t v z n = 0) ∧
    x 5+x 6+x 7 = D ∧
    (∑ j, T j) = (∑ j, Y j) ∧
    (∑ j, Y j) = increment z n + exterior E.p current V.walls V.a V.b ∧
    (∀ j, |T j - Y j| ≤ widths H R S j) ∧
    ∀ w : Table, |w ⬝ᵥ T - w ⬝ᵥ Y| ≤ radius w H R S := by
  intro m x T D Y H data R S
  have cl := closed_book V hg
  obtain ⟨hb,h₅,h₆,h₇,hstop⟩ := Film.allocation cl V.ordered.le tr
  have hu : CoupledErrors D R S (x 5) (x 6) (x 7) :=
    from_one_path cl V.ordered.le tr checked hq hv
  have hy : (∑ j, Y j) = increment z n + exterior E.p current V.walls V.a V.b :=
    conservative V P c _ _ _
  refine ⟨(governing hg.1).2.1,phase_flux V.bounded E.smooth (coupled_in V hg),
    cl,?_,hb,h₅,h₆,h₇,hstop,hu.2.2,?_,hy,estimate_bound V P B hc hg he hu⟩
  · intro i
    fin_cases i <;> rfl
  · obtain ⟨u,w,_,_,hu',hw',ht⟩ := error_coordinates.mp hu
    unfold T
    rw [hu',hw',ht,restore V hg,total_entries,hy,faceInput]
    unfold D storage
    ring

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.coupled_in
#print axioms Kasumi.Impact.Atlas.Calorimetry.from_history
