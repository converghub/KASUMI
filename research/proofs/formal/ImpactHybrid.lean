import ImpactBandRange
import ImpactRelaxCertificate

/-! A mixed analytic / numerical caloric monitor. The bulk and lateral
moments are retained exactly. Axial momentum is condensed in two cells
at the endpoints, and only resistance uses a stopped time integrator. -/
noncomputable section
namespace Kasumi.Impact.Hybrid
open Coarse Film Relax

variable (d : Setup) {S : Stack} (w : Window S)

def physical := ∑ i, Solution.heating d w ones i

def temporal (N : ℕ) := (decay (initial d w) w.start w.finish)^2 -
    (be (initial d w) (step w N) N)^2

def iteration (N : ℕ) := (be (initial d w) (step w N) N)^2 - (run d w N N)^2

def bias (N : ℕ) := temporal d w N + iteration d w N
def scale (N : ℕ) := (initial d w)^2 * step w N

def reading (A B f g : ℝ) (N : ℕ) :=
  let z := track (initial d w) (run d w N)
  let m := Solution.ledger d w
  (stored d w w.finish + finalLoss d w B g) -
    (stored d w w.start + initialLoss d w A f) -
    dragTotal d w + CompareFV.increment z N + m.exterior - m.work

def channels (A B f g : ℝ) (N : ℕ) : Fin 8 → ℝ :=
  let q := Solution.heating d w ones
  ![q 0,q 1,q 2,q 3,q 4,spatial d w A B f g,temporal d w N,iteration d w N]

theorem field_balance (h : S.Oriented) :
    let m := Solution.ledger d w
    physical d w = m.last-m.first + m.exterior - m.work := by
  rw [physical,Solution.totals d w h]
  exact (Coupled.Balance.heat_sum (Solution.five d w h)).1

variable {A B f g : ℝ} {N : ℕ}

theorem time_costs (h : S.Oriented) (hn : 0 < N) :
    -scale d w N ≤ temporal d w N ∧ temporal d w N < 0 ∧
    -2 * scale d w N ≤ iteration d w N ∧ iteration d w N < 0 := by
  have hz := run_path d w hn
  have ht := time_interval d w h hn hz
  have hi := iteration_run d w h hn
  have hs := signed d w h hn hz
  dsimp only at ht hi hs
  unfold temporal iteration scale
  rw [hs.2.1] at ht
  rw [hs.2.2.1] at hi
  exact ⟨by rw [neg_mul] at ht; exact ht.1,ht.2,by rw [←mul_assoc]; exact hi.1,hi.2⟩

theorem signed_bias (h : S.Oriented) (hn : 0 < N) :
    CompareFV.increment (track (initial d w) (run d w N)) N - dragTotal d w = bias d w N := by
  have hs := signed d w h hn (run_path d w hn)
  have he := hs.2.2.2
  rw [hs.2.1,hs.2.2.1] at he
  exact he.symm

theorem defect (h : S.Oriented) (hn : 0 < N) (A B f g : ℝ) :
    reading d w A B f g N - physical d w = spatial d w A B f g + bias d w N := by
  unfold reading spatial
  rw [field_balance d w h,finish_storage d w h,start_storage d w h,←signed_bias d w h hn]
  ring

theorem balance (h : S.Oriented) (hn : 0 < N) (A B f g : ℝ) :
    let x := channels d w A B f g N
    (∑ i, x i) = reading d w A B f g N ∧
    (∀ j : Fin 5, x (j.castLE (by decide)) = Solution.heating d w ones j ∧
      0 < x (j.castLE (by decide))) ∧
    (x 5 = spatial d w A B f g ∧ x 6 = temporal d w N ∧ x 7 = iteration d w N) := by
  intro x
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · have hd := defect d w h hn A B f g
    rw [physical,Fin.sum_univ_five,bias] at hd
    rw [Fin.sum_univ_eight]
    change (((((((Solution.heating d w ones 0 + Solution.heating d w ones 1)
      + Solution.heating d w ones 2) + Solution.heating d w ones 3) +
      Solution.heating d w ones 4) + spatial d w A B f g) + temporal d w N)
      + iteration d w N) = _
    linarith only [hd]
  intro j
  have hp := Solution.strictly_positive d w h j
  rw [←Solution.totals d w h] at hp
  fin_cases j <;> exact ⟨rfl,hp⟩

end Kasumi.Impact.Hybrid
#print axioms Kasumi.Impact.Hybrid.field_balance
#print axioms Kasumi.Impact.Hybrid.time_costs
#print axioms Kasumi.Impact.Hybrid.signed_bias
#print axioms Kasumi.Impact.Hybrid.defect
#print axioms Kasumi.Impact.Hybrid.balance
