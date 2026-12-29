import ImpactCylinderRimSample

/-! Five positive physical sources and three signed errors in the same moving
cell. The spatial channel includes the discrepancy of the chosen reduced
model. The numerical upper bounds concern the same finite-volume history. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control CompareFV Film
variable {C F P U : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype U]
  {g : P → StiffPhase.EOS} {M : Scheme C F P U} {q : ℝ → FaceHeat.State C P U}
  {t : ℕ → ℝ} {w z : ℕ → FaceHeat.State C P U} {N : ℕ} {a b T : ℝ}
  {P₀ : FVTube.Plan C P U} {r c}

theorem eight_in_band (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (tr : Trial g M q t w z N 0 T) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc 0 T, P₀.domain (q s)) (hw : ∀ i, i ≤ N → P₀.domain (w i)) :
    let m := report r f c v T a b
    let x := Balance.allocation M q t w z N 0 T m
    let D := Balance.reading z N m - total m
    let y : Fin 8 → ℝ := ![m.front,m.drag,m.fluid,m.solid,m.slip,D,0,0]
    let data := FVTube.fromPath g M t N z P₀
    let R := FVTube.semiError t N data
    let S := FVTube.beError M t N data
    let probe := Control.unit (window r c v T a b)
    x = Balance.allocation M q t w z N 0 T (Rim.ledger r f c (sides r c T a b) 0 T) ∧
    (∑ i, x i) = Balance.reading z N m ∧
    (∀ i : Fin 5, x (i.castLE (by decide)) =
      Flow.heats (flight r f c v) (traction r f c v) probe i ∧
      0 < x (i.castLE (by decide))) ∧
    x 5 = FaceHeat.internal (q T) - FaceHeat.internal (z 0) - (m.last - m.first) ∧
    x 6 = FaceHeat.internal (w N) - FaceHeat.internal (q T) ∧
    x 7 = FaceHeat.internal (z N) - FaceHeat.internal (w N) ∧
    (x 7 = CompareFV.defect M t z N ↔ FiveTerms.drift M t w z N = 0) ∧
    x 5 + x 6 + x 7 = D ∧
    (∀ i, |x i-y i| ≤ Solution.radii R S i) ∧
    ∀ α : Fin 8 → ℝ, |∑ i, α i * (x i-y i)| ≤ margin R S (α 5) (α 6) (α 7) := by
  intro m x D y data R S probe
  obtain ⟨_,_,_,h₀,_,h₁⟩ := final_balance hT (Boost.moved_compact v band_spatial
    (band_sample h hT ht).compact) (smooth_flight r f c v) (band_law f v h hT ht)
      (flight_measurable r f c v) tr checked hq hw
  refine ⟨?_,h₀,?_,h₁⟩
  · unfold x m
    rw [band_report]
  obtain ⟨_,_,_,hf,hd,hl,hs,hv⟩ := band_balance f v h hT ht
  intro k
  fin_cases k
  · exact ⟨rfl,hf⟩
  · exact ⟨rfl,hd⟩
  · exact ⟨rfl,hl⟩
  · exact ⟨rfl,hs⟩
  exact ⟨rfl,hv⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.eight_in_band
