import ImpactWindowRecovery

/-! A posteriori use with one checked finite-volume history. Only observed boundary and endpoint data enter the two offsets. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable (h : MaterialConditions r k₀ S)
include h

open Control CompareFV Film
variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → FaceHeat.State C P A}
  {t : ℕ → ℝ} {u z : ℕ → FaceHeat.State C P A} {N : ℕ} {a b : ℝ}
  {P₀ : FVTube.Plan C P A} {ws : List Wall}

theorem history (v : Models r) (i : Bool) (ξ : X) (hy : ξ 2 < 2) (s : Rim.Sample r c ws a b)
    (tr : Trial g M q t u z N a b) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hu : ∀ i, i ≤ N → P₀.domain (u i)) :
    let m := report r f c S ws a b (Stability.heat v)
    let data := FVTube.fromPath g M t N z P₀
    let x := Balance.allocation M q t u z N a b m
    let o := inspect S v
    let b₀ := mergedBook f c o ws a b
    let D := increment z N - (b₀.last - b₀.first)
    let R := FVTube.semiError t N data
    let U := FVTube.beError M t N data
    let W := width r (Control.unit (slab a b ws))
    (∑ i, x i) + m.work = increment z N + m.exterior ∧
    (∀ i : Fin 5, 0 < x (i.castLE (by decide))) ∧
    (∀ p i, i ≠ 0 → x i = Balance.allocation M q t u z N a b (report r f c S ws a b p) i) ∧
    CoupledErrors D R U (x 5) (x 6) (x 7) ∧
    ∀ d w α β γ,
      |observe d w m + α*x 5 + β*x 6 + γ*x 7 -
        decode f c ws a b d w D α (readTrace r c S i ξ) o| ≤
        price d w W R U α β γ := by
  intro m data x o b₀ D R U W
  have he : m.last - m.first = b₀.last - b₀.first := by
    dsimp only [m]
    rw [(recorded f c h v s).2]
    rfl
  have e : increment z N - (m.last - m.first) = D := by rw [he]
  have H := arc_path v f c s tr checked hq hu
  simp only [←report_eq f c h] at H
  refine ⟨H.1,H.2.1,H.2.2.1,?_,?_⟩
  · rw [←e]
    exact H.2.2.2.1
  intro d w α β γ
  rw [computed f c h s d w D α v i ξ hy,←e]
  exact H.2.2.2.2 d w α β γ

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.history
