import ImpactAtlasPrice

/-! The closure radius enters the spatial estimate. The two numerical distances are propagated from a single stopped history. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

open CompareFV FaceHeat Film
variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → FaceHeat.State C P A}
  {t : ℕ → ℝ} {v z : ℕ → FaceHeat.State C P A} {N : ℕ} {a b : ℝ}
  {P₀ : FVTube.Plan C P A}

theorem error_set (m : Balance.Ledger) {B : ℝ} (hb : |gap m| ≤ B)
    (hab : a ≤ b)
    (tr : Trial g M q t v z N a b) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hv : ∀ i, i ≤ N → P₀.domain (v i)) :
    let x := Balance.allocation M q t v z N a b m
    let data := FVTube.fromPath g M t N z P₀
    admissible (Balance.reading z N m - total m) B
      (FVTube.semiError t N data) (FVTube.beError M t N data) (x 5) (x 6) (x 7) := by
  intro x data
  obtain ⟨_,hx,hy,hz,_⟩ := signed m hab tr
  obtain ⟨r,s⟩ := FVTube.one_path tr checked hq hv
  refine ⟨_,hb,error_coordinates.mpr ⟨_,_,r,s,?_,?_,?_⟩⟩
  · unfold x
    rw [hx,Balance.reading,Balance.book,Slab.Book.net,increment,gap]
    dsimp only
    ring
  · unfold x
    rw [hy]
    ring
  · unfold x
    rw [hz]
    ring

open Flow
variable {I : Type} [Fintype I] {p : Mesh I} {J : Loads I} {ws : List Wall}

theorem reconstructed (hab : a < b) (hk : IsCompact (closure (cell (slab a b ws))))
    (hc : SmoothFlux p) (hm : MeasurableHeat p J)
    (tr : Trial g M q t v z N a b) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hv : ∀ i, i ≤ N → P₀.domain (v i)) :
    let m := ledger p J ws a b
    let x := Balance.allocation M q t v z N a b m
    let B := budget p J (unit (slab a b ws))
    let data := FVTube.fromPath g M t N z P₀
    let D := Balance.reading z N m - total m
    let r := FVTube.semiError t N data
    let s := FVTube.beError M t N data
    |Balance.reading z N m - ∑ i, x i| ≤ B ∧
      admissible D B r s (x 5) (x 6) (x 7) ∧
      ∀ α β γ, |α*x 5+β*x 6+γ*x 7-α*D| ≤ price B r s α β γ := by
  intro m x B data D r s
  have he := gap_bound hab hk hc hm
  have h := error_set m he hab.le tr checked hq hv
  refine ⟨?_,h,protected_error h⟩
  have e : (∑ i, x i) + gap m = Balance.reading z N m := (signed m hab.le tr).1
  rw [←e,add_sub_cancel_left]
  exact he

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.error_set
#print axioms Kasumi.Impact.Atlas.Control.reconstructed
