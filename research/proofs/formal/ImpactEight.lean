import ImpactError
import ImpactSolution

/-! Eight signed channels, simultaneous bounds and a joint support
function for arbitrary weighted readings. The numerical domain and
stability tests are hypotheses, never solution-error bounds. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Film CompareFV FaceHeat

def prediction (d : Setup) {S : Stack} (w : Window S) (inc : ℝ) : Fin 8 → ℝ :=
  ![4*w.events,dragTotal d w,liquidTotal d w,solidTotal d w,slipTotal d w,
    inc-storage d w,0,0]

def radii (r s : ℝ) : Fin 8 → ℝ := ![0,0,0,0,0,r,r+s,s]

theorem simultaneous {T D F S L v r s x y z : ℝ} (h : CoupledErrors v r s x y z) :
    ∀ i : Fin 8, |(![T,D,F,S,L,x,y,z] : Fin 8 → ℝ) i - ![T,D,F,S,L,v,0,0] i| ≤ radii r s i := by
  intro i
  have hx := h.1
  have hz := h.2.1
  have hy := weighted_error h 0 1 0
  norm_num [margin] at hy
  fin_cases i <;> simp [radii,hx,hy,hz]

theorem linear_reading {T D F S L v r s x y z : ℝ} (h : CoupledErrors v r s x y z)
    (c : Fin 8 → ℝ) :
    |(∑ i, c i * ((![T,D,F,S,L,x,y,z] : Fin 8 → ℝ) i -
          (![T,D,F,S,L,v,0,0] : Fin 8 → ℝ) i))| ≤ margin r s (c 5) (c 6) (c 7) := by
  rw [Fin.sum_univ_eight]
  change |c 0*(T-T)+c 1*(D-D)+c 2*(F-F)+c 3*(S-S)+c 4*(L-L)+
    c 5*(x-v)+c 6*(y-0)+c 7*(z-0)| ≤ _
  convert weighted_error h (c 5) (c 6) (c 7) using 2
  ring

variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → State C P A} {t : ℕ → ℝ}
  {v z : ℕ → State C P A} {N : ℕ} {P₀ : FVTube.Plan C P A}
  (d : Setup) {S : Stack} (w : Window S)

theorem eight (ho : S.Oriented)
    (tr : Trial g M q t v z N w.start w.finish) :
    let x := Balance.allocation M q t v z N w.start w.finish (ledger d w)
    (∑ i, x i) = Balance.reading z N (ledger d w) ∧
    x = ![4*w.events,dragTotal d w,liquidTotal d w,solidTotal d w,slipTotal d w,
      x 5,x 6,x 7] ∧ (∀ i : Fin 5, 0 < x (i.castLE (by decide))) ∧
    x 5+x 6+x 7 = increment z N - storage d w ∧
    (x 7 = CompareFV.defect M t z N ↔ FiveTerms.drift M t v z N = 0) := by
  intro x
  obtain ⟨total,hx,hy,hz,it⟩ := allocation (five d w ho) (ordered_time w).le tr
  refine ⟨total,?_,?_,?_,it⟩
  · have s := entries d w ho
    have e (i : Fin 5) := congrFun s i
    funext i
    fin_cases i
    · exact e 0
    · exact e 1
    · exact e 2
    · exact e 3
    · exact e 4
    all_goals rfl
  · intro i
    have p := strictly_positive d w ho i
    fin_cases i <;> exact p
  unfold x
  rw [hx,hy,hz,increment,storage_change d w ho]
  ring

theorem certificate (ho : S.Oriented)
    (tr : Trial g M q t v z N w.start w.finish)
    (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc w.start w.finish, P₀.domain (q s))
    (hv : ∀ i, i ≤ N → P₀.domain (v i)) :
    let x := Balance.allocation M q t v z N w.start w.finish (ledger d w)
    let y := prediction d w (increment z N)
    let data := FVTube.fromPath g M t N z P₀
    let r := FVTube.semiError t N data
    let s := FVTube.beError M t N data
    (∀ i, |x i-y i| ≤ radii r s i) ∧
    (∀ c : Fin 8 → ℝ, |∑ i, c i * (x i-y i)| ≤ margin r s (c 5) (c 6) (c 7)) ∧
    (∑ i, y i) = Balance.reading z N (ledger d w) := by
  intro x y data r s
  have p := from_one_path (five d w ho) (ordered_time w).le tr checked hq hv
  dsimp only at p
  rw [storage_change d w ho] at p
  obtain ⟨eqn,hx,_⟩ := eight d w ho tr
  have e : x = _ := hx
  have weighted : ∀ c : Fin 8 → ℝ, |∑ i, c i * (x i-y i)| ≤
      margin r s (c 5) (c 6) (c 7) := by
    rw [e]
    exact linear_reading p
  refine ⟨?_,weighted,?_⟩
  · rw [e]
    exact simultaneous p
  have k := weighted (fun _ => 1)
  simp only [one_mul,common_weight,Finset.sum_sub_distrib,abs_nonpos_iff,sub_eq_zero] at k
  exact k.symm.trans eqn

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.simultaneous
#print axioms Kasumi.Impact.Solution.linear_reading
#print axioms Kasumi.Impact.Solution.eight
#print axioms Kasumi.Impact.Solution.certificate
