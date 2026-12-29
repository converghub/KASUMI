import ImpactAtlasCheck
import ImpactAtlasPath
import ImpactEight

/-! Main theorem on graph cells. The continuous and discrete trajectories have a common observation interval. The spatial channel includes the modeling difference to the selected continuum fields. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

open Flow CompareFV Film
variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → FaceHeat.State C P A}
  {t : ℕ → ℝ} {v z : ℕ → FaceHeat.State C P A} {N : ℕ} {a b : ℝ}
  {P₀ : FVTube.Plan C P A}

variable {I : Type} [Fintype I] {p : Mesh I} {J : Loads I} {ws : List Wall}

theorem final_balance (hab : a < b)
    (hk : IsCompact (closure (cell (slab a b ws)))) (hc : SmoothFlux p)
    (h : CoupledLaw p J (cell (slab a b ws))) (hm : MeasurableHeat p J)
    (tr : Trial g M q t v z N a b) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hv : ∀ i, i ≤ N → P₀.domain (v i)) :
    let m := ledger p J ws a b
    let x := Balance.allocation M q t v z N a b m
    let D := Balance.reading z N m - total m
    let y : Fin 8 → ℝ := ![m.front,m.drag,m.fluid,m.solid,m.slip,D,0,0]
    let data := FVTube.fromPath g M t N z P₀
    let r := FVTube.semiError t N data
    let s := FVTube.beError M t N data
    Distribution p J (cell (slab a b ws)) ∧
    (∀ i k, net p (flux i k) (slab a b ws) (fun _ => 1) =
      account (source i k) (rhs J i k) p (unit (slab a b ws))) ∧
    Balance.Closed m ∧ (∑ i, x i) = Balance.reading z N m ∧
    (∀ i : Fin 5, x (i.castLE (by decide)) = heats p J (unit (slab a b ws)) i ∧
      0 ≤ x (i.castLE (by decide))) ∧
    x 5 = FaceHeat.internal (q b) - FaceHeat.internal (z 0) - (m.last - m.first) ∧
    x 6 = FaceHeat.internal (v N) - FaceHeat.internal (q b) ∧
    x 7 = FaceHeat.internal (z N) - FaceHeat.internal (v N) ∧
    (x 7 = CompareFV.defect M t z N ↔ FiveTerms.drift M t v z N = 0) ∧
    x 5+x 6+x 7 = D ∧
    (∀ i, |x i-y i| ≤ Solution.radii r s i) ∧
    ∀ c : Fin 8 → ℝ, |∑ i, c i * (x i-y i)| ≤ margin r s (c 5) (c 6) (c 7) := by
  intro m x D y data r s
  have cl : Balance.Closed m := closed hab hk hc h hm
  obtain ⟨hc',e,f,j,l⟩ := allocation cl hab.le tr
  have de : D = increment z N - (m.last - m.first) := by
    unfold D
    rw [Balance.reading,Balance.book,Slab.Book.net,total]
    dsimp only
    linarith only [cl.1]
  have he : CoupledErrors D r s (x 5) (x 6) (x 7) := by
    rw [de]
    exact from_one_path cl hab.le tr checked hq hv
  refine ⟨distributional hc h,phase_flux hk hc h,cl,hc',?_,e,f,j,l,he.2.2,?_,?_⟩
  · intro i
    have hn := (five_flux hk hc h hm).2 i
    fin_cases i <;> exact ⟨rfl,hn⟩
  · exact Solution.simultaneous (T := m.front) (D := m.drag) (F := m.fluid)
      (S := m.solid) (L := m.slip) he
  exact Solution.linear_reading (T := m.front) (D := m.drag) (F := m.fluid)
    (S := m.solid) (L := m.slip) he

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.final_balance
