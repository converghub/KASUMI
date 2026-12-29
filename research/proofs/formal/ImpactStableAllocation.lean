import ImpactStableBook

/-! The raw energy measurement and all three numerical errors are unchanged. A heat reading with pressure work removed must change. -/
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

theorem allocation_shift (m : Balance.Ledger) (d : ℝ) (i : Fin 8) :
    Balance.allocation M q t u z N a b (swap m d) i =
      Balance.allocation M q t u z N a b m i + if i = 0 then d else 0 := by
  fin_cases i <;> simp [Balance.allocation,FiveTerms.parts,Balance.book,swap,Slab.Book.change]

theorem raw_fixed (m : Balance.Ledger) (d : ℝ) :
    Balance.reading z N (swap m d) + (swap m d).work =
      Balance.reading z N m + m.work := by
  simp only [Balance.reading,Balance.book,Slab.Book.net,swap]
  ring

theorem same_residual (m : Balance.Ledger) (d : ℝ) :
    Balance.reading z N (swap m d) - Control.total (swap m d) =
      Balance.reading z N m - Control.total m := by
  simp only [Balance.reading,Balance.book,Slab.Book.net,swap,Control.total]
  ring

theorem same_errors (h : Sample r ws a b) (l p : ℝ) (i : Fin 8) (hi : i ≠ 0) :
    Balance.allocation M q t u z N a b (book r f ws a b p) i =
      Balance.allocation M q t u z N a b (book r f ws a b l) i := by
  rw [move f h l p,allocation_shift,if_neg hi,add_zero]

theorem channel_bounds (h : Sample r ws a b)
    (tr : Trial g M q t u z N a b) (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a b, P₀.domain (q s)) (hu : ∀ i, i ≤ N → P₀.domain (u i)) :
    let m := book r f ws a b (heat v)
    let data := FVTube.fromPath g M t N z P₀
    let x := Balance.allocation M q t u z N a b m
    let D := increment z N - (m.last - m.first)
    let R := FVTube.semiError t N data
    let S := FVTube.beError M t N data
    (∑ i, x i) + m.work = increment z N + m.exterior ∧
    CoupledErrors D R S (x 5) (x 6) (x 7) ∧
    (∀ i : Fin 5, 0 < x (i.castLE (by decide))) ∧
    ∀ p i, i ≠ 0 → x i = Balance.allocation M q t u z N a b (book r f ws a b p) i := by
  intro m data x D R S
  have hc := closes v f h
  refine ⟨?_,from_one_path hc h.time.le tr checked hq hu,?_,
    fun p i hi => same_errors f h p _ i hi⟩
  · have he : (∑ i, x i) = Balance.reading z N m := (allocation hc h.time.le tr).1
    rw [he,Balance.reading,Balance.book,Slab.Book.net]
    dsimp only
    ring
  · intro i
    have hpos := all_positive v f (sees h) i
    fin_cases i <;> exact hpos

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.allocation_shift
#print axioms Kasumi.Impact.Atlas.Rail.Stability.raw_fixed
#print axioms Kasumi.Impact.Atlas.Rail.Stability.same_residual
#print axioms Kasumi.Impact.Atlas.Rail.Stability.same_errors
#print axioms Kasumi.Impact.Atlas.Rail.Stability.channel_bounds
