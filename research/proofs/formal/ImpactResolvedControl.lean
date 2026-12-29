import ImpactResolvedIntegral
import ImpactAtlasControl

/-! On each observation slab all five heat readings, signed work and
the ledger are recovered without a surface load as input. The eight
entries use the same prescribed discrete histories in both reconstructions. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled Flow Control Set

variable {I : Type} [Fintype I] {p : Mesh I} {M : I → Model} {J K : Loads I}
  {U : Set X} {ws : List Wall} {a b : ℝ}

theorem ledger_exact (h : OnEdges (Labelled M J) p U) (hs : cell (slab a b ws) ⊆ U) :
    ledger p (decode M) ws a b = ledger p J ws a b := by
  obtain ⟨he,hw⟩ := readings_exact h (unit_support.trans hs)
  simp only [ledger,he,hw]

theorem ledger_unique (h : OnEdges (Labelled M J) p U) (k : OnEdges (Labelled M K) p U)
    (hs : cell (slab a b ws) ⊆ U) : ledger p J ws a b = ledger p K ws a b :=
  (ledger_exact h hs).symm.trans (ledger_exact k hs)

theorem slab_readings (h : RegularField M p U) (hs : cell (slab a b ws) ⊆ U)
    (hk : IsCompact (closure (cell (slab a b ws)))) :
    IntegrableReadings p (decode M) (unit (slab a b ws)) ∧
    ∀ J, OnEdges (Labelled M J) p U →
      IntegrableReadings p J (unit (slab a b ws)) ∧
      heats p (decode M) (unit (slab a b ws)) = heats p J (unit (slab a b ws)) ∧
      work p (decode M) (unit (slab a b ws)) = work p J (unit (slab a b ws)) ∧
      ledger p (decode M) ws a b = ledger p J ws a b := by
  obtain ⟨K,hk',hm⟩ := h.2
  have hu := unit_support.trans hs
  refine ⟨integrable_exact hk' hm hu (unit_nice _) (unit_compact hk),fun J hj => ?_⟩
  obtain ⟨he,hw⟩ := readings_exact hj hu
  exact ⟨integrable_agree (edges_unique hj hk') hm hu (unit_nice _) (unit_compact hk),
    he,hw,ledger_exact hj hs⟩

theorem slab_balance (h : RegularField M p (cell (slab a b ws))) (hab : a < b)
    (hk : IsCompact (closure (cell (slab a b ws)))) (hc : SmoothFlux p) :
    IntegrableReadings p (decode M) (unit (slab a b ws)) ∧
    Distribution p (decode M) (cell (slab a b ws)) ∧
    (∀ i q, net p (flux i q) (slab a b ws) (fun _ => 1) =
      account (source i q) (rhs (decode M) i q) p (unit (slab a b ws))) ∧
    Balance.Closed (ledger p (decode M) ws a b) ∧
    net p current (slab a b ws) (fun _ => 1) - work p (decode M) (unit (slab a b ws)) =
      ∑ i, heats p (decode M) (unit (slab a b ws)) i ∧
    ∀ i, 0 ≤ heats p (decode M) (unit (slab a b ws)) i := by
  have hh := (coupled_iff.mp h.1).1
  obtain ⟨J,hj,he,hm⟩ := regular_iff.mp h
  refine ⟨integrable_exact he hm unit_support (unit_nice _) (unit_compact hk),
    distributional hc hh,phase_flux hk hc hh,?_,?_⟩
  · rw [ledger_exact he (Subset.refl _)]
    exact closed hab hk hc hj hm
  obtain ⟨hh',hw⟩ := readings_exact he unit_support
  rw [hh',hw]
  exact five_flux hk hc hj hm

open CompareFV Film
variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {S : Scheme C F P A} {q : ℝ → FaceHeat.State C P A}
  {t : ℕ → ℝ} {v z : ℕ → FaceHeat.State C P A} {N : ℕ}
  {P₀ : FVTube.Plan C P A}

theorem allocation_unique (h : OnEdges (Labelled M J) p U) (k : OnEdges (Labelled M K) p U)
    (hs : cell (slab a b ws) ⊆ U) (S : Scheme C F P A) (q : ℝ → FaceHeat.State C P A)
    (t : ℕ → ℝ) (v z : ℕ → FaceHeat.State C P A) (N : ℕ) :
    Balance.allocation S q t v z N a b (ledger p J ws a b) =
      Balance.allocation S q t v z N a b (ledger p K ws a b) :=
  congrArg (Balance.allocation S q t v z N a b) (ledger_unique h k hs)

theorem recovered_balance (h : RegularField M p (cell (slab a b ws))) (hab : a < b)
    (hk : IsCompact (closure (cell (slab a b ws)))) (hc : SmoothFlux p)
    (tr : Trial g S q t v z N a b) (checked : FVTube.Checked g S t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hv : ∀ i, i ≤ N → P₀.domain (v i)) :
    let m := ledger p (decode M) ws a b
    let x := Balance.allocation S q t v z N a b m
    let D := Balance.reading z N m - total m
    let y : Fin 8 → ℝ := ![m.front,m.drag,m.fluid,m.solid,m.slip,D,0,0]
    let data := FVTube.fromPath g S t N z P₀
    let r := FVTube.semiError t N data
    let s := FVTube.beError S t N data
    IntegrableReadings p (decode M) (unit (slab a b ws)) ∧
    (∀ J, OnEdges (Labelled M J) p (cell (slab a b ws)) →
      m = ledger p J ws a b ∧ x = Balance.allocation S q t v z N a b (ledger p J ws a b)) ∧
    Balance.Closed m ∧ (∑ i, x i) = Balance.reading z N m ∧
    (∀ i : Fin 5, x (i.castLE (by decide)) = heats p (decode M) (unit (slab a b ws)) i ∧
      0 ≤ x (i.castLE (by decide))) ∧
    x 5 = FaceHeat.internal (q b) - FaceHeat.internal (z 0) - (m.last - m.first) ∧
    x 6 = FaceHeat.internal (v N) - FaceHeat.internal (q b) ∧
    x 7 = FaceHeat.internal (z N) - FaceHeat.internal (v N) ∧
    (x 7 = CompareFV.defect S t z N ↔ FiveTerms.drift S t v z N = 0) ∧
    x 5+x 6+x 7 = D ∧
    (∀ i, |x i-y i| ≤ Solution.radii r s i) ∧
    ∀ c : Fin 8 → ℝ, |∑ i, c i * (x i-y i)| ≤ margin r s (c 5) (c 6) (c 7) := by
  obtain ⟨J,hj,he,hm⟩ := regular_iff.mp h
  have hle := ledger_exact he (Subset.refl _)
  have hfe := (readings_exact he unit_support).1
  refine ⟨integrable_exact he hm unit_support (unit_nice _) (unit_compact hk),?_,?_⟩
  · intro K kt
    have e := ledger_exact kt (Subset.refl _)
    exact ⟨e,congrArg (Balance.allocation S q t v z N a b) e⟩
  rw [hle,hfe]
  exact (final_balance hab hk hc hj hm tr checked hq hv).2.2

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.ledger_exact
#print axioms Kasumi.Impact.Atlas.Resolved.ledger_unique
#print axioms Kasumi.Impact.Atlas.Resolved.slab_readings
#print axioms Kasumi.Impact.Atlas.Resolved.slab_balance
#print axioms Kasumi.Impact.Atlas.Resolved.allocation_unique
#print axioms Kasumi.Impact.Atlas.Resolved.recovered_balance
