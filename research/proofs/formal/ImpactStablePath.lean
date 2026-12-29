import ImpactStableArcRisk

/-! A reference-independent centre from one observable control volume and a stopped history. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

open Control CompareFV Film
variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → FaceHeat.State C P A}
  {t : ℕ → ℝ} {u z : ℕ → FaceHeat.State C P A} {N : ℕ} {a b : ℝ}
  {P₀ : FVTube.Plan C P A} {ws : List Wall}

variable (c : Rim.Arc)

def estimate (r : Rig) (f : Profile) (c : Rim.Arc) (ws : List Wall) (a b : ℝ)
    (d : ℝ) (w : Fin 5 → ℝ) (D α : ℝ) :=
  observe d w (arcBook r f c ws a b (cap r/2)) + α*D

theorem arc_path (h : Rim.Sample r c ws a b)
    (tr : Trial g M q t u z N a b) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hu : ∀ i, i ≤ N → P₀.domain (u i)) :
    let m := arcBook r f c ws a b (heat v)
    let data := FVTube.fromPath g M t N z P₀
    let x := Balance.allocation M q t u z N a b m
    let D := increment z N - (m.last - m.first)
    let R := FVTube.semiError t N data
    let S := FVTube.beError M t N data
    let W := width r (Control.unit (slab a b ws))
    (∑ i, x i) + m.work = increment z N + m.exterior ∧
    (∀ i : Fin 5, 0 < x (i.castLE (by decide))) ∧
    (∀ p i, i ≠ 0 → x i = Balance.allocation M q t u z N a b (arcBook r f c ws a b p) i) ∧
    CoupledErrors D R S (x 5) (x 6) (x 7) ∧
    ∀ d w α β γ,
      |observe d w m + α*x 5 + β*x 6 + γ*x 7 - estimate r f c ws a b d w D α| ≤
        price d w W R S α β γ := by
  intro m data x D R S W
  have hc := arc_closed v f c h
  have er : CoupledErrors D R S (x 5) (x 6) (x 7) := from_one_path hc h.time.le tr checked hq hu
  refine ⟨?_,?_,?_,er,?_⟩
  · have he : (∑ i, x i) = Balance.reading z N m := (allocation hc h.time.le tr).1
    rw [he,Balance.reading,Balance.book,Slab.Book.net]
    dsimp only
    ring
  · intro i
    have hpos := all_positive v f (Rim.sees h) i
    rw [←arc_eq f c (Rim.sees h)] at hpos
    fin_cases i <;> exact hpos
  · intro p i hi
    dsimp only [x,m]
    rw [arc_move f c h p (heat v),allocation_shift,if_neg hi,add_zero]
  · intro d w α β γ
    have hr : 0 ≤ R := (abs_nonneg _).trans er.1
    have hs : 0 ≤ S := (abs_nonneg _).trans er.2.1
    apply (arc_risk f c h d w D α β γ _ _ hr hs).mpr _ v _ _ _ er
    simp only [estimate,sub_self,abs_zero,zero_add,W,le_refl]

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_path
