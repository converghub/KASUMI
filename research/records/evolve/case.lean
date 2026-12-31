import evolve_grid
import evolve_shear

noncomputable section
namespace Kasumi.Evolve.Case
open Coupled General General.Thermal Grid Moving

def tile0 : Cell where
  span := ![⟨(0), (1), by norm_num⟩,
            ⟨(-1), (1), by norm_num⟩,
            ⟨(-1), (1), by norm_num⟩,
            ⟨(-1), (1), by norm_num⟩]
  data t a b c := (if t then (1537 / 1024)
    else (if a then (if b then (if c then (513 / 1024)
          else (3589 / 7168))
        else (if c then (3587 / 7168)
          else (3585 / 7168)))
      else (if b then (if c then (3583 / 7168)
          else (3581 / 7168))
        else (if c then (3579 / 7168)
          else (511 / 1024)))))

theorem certified0 : tile0.certified (1 / 1024) := by
  intro t a b c
  cases t <;> cases a <;> cases b <;> cases c <;>
    norm_num [tile0, Edge.atEnd, abs_of_nonneg, abs_of_nonpos]

def tiles : Fin 1 → Cell := ![tile0]

theorem valid (j : Fin 1) : (tiles j).certified (1 / 1024) := by
  fin_cases j
  · exact certified0

theorem cover (x : X) (hx : x ∈ box) :
    ∃ j, (tiles j).contains x := by
  have t := hx.1
  have u := hx.2.1
  have h1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := abs_le.mp (hx.2.2 0)
  have h2 : -1 ≤ x 2 ∧ x 2 ≤ 1 := abs_le.mp (hx.2.2 1)
  have h3 : -1 ≤ x 3 ∧ x 3 ≤ 1 := abs_le.mp (hx.2.2 2)
  refine ⟨0, ?_⟩
  change tile0.contains x
  intro k
  fin_cases k
  · change (0) ≤ x 0 ∧ x 0 ≤ (1)
    exact ⟨t, u⟩
  · change (-1) ≤ x 1 ∧ x 1 ≤ (1)
    exact ⟨h1.1, h1.2⟩
  · change (-1) ≤ x 2 ∧ x 2 ≤ (1)
    exact ⟨h2.1, h2.2⟩
  · change (-1) ≤ x 3 ∧ x 3 ≤ (1)
    exact ⟨h3.1, h3.2⟩

theorem guarantee :
    ∃ p, Seeded halfSeed p ∧
      ∀ v, Seeded halfSeed v → ∀ i, ∀ x ∈ box, ∀ j, (tiles j).contains x →
        |reconstructed (tiles j).interpolate i x - (v.field () i).e x| ≤ (3073 / 1048576) := by
  refine ⟨_, started (constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)), ?_⟩
  intro v hv i x hx j hj
  exact (cell_energy hv (valid j) i hx hj).trans (by norm_num)

theorem guarantee_moving (a U : ℝ) :
    (∃ w, Data a U halfSeed w) ∧
    ∀ w, Data a U halfSeed w → ∀ x ∈ zone a U,
      (∃ j, (tiles j).contains (back a U x)) ∧
      ∀ j, (tiles j).contains (back a U x) → ∀ i,
        accuracy (physical a U (squareField (tiles j).interpolate))
          (physical a U w) i x (1 / 1024) := by
  have hs : Schedule halfSeed := constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)
  have hd : seedDense halfSeed := seed_constant (by norm_num : (0:ℝ) < 1/2)
  refine ⟨(moving_ibvp a U hs).1, ?_⟩
  intro w hw x hx
  refine ⟨cover _ hx, ?_⟩
  intro j hj
  exact moving_state a U hs (fun _ _ => le_rfl) hd hw hx
    (cell_amplitude (valid j) hj)

end Kasumi.Evolve.Case
#print axioms Kasumi.Evolve.Case.certified0
#print axioms Kasumi.Evolve.Case.valid
#print axioms Kasumi.Evolve.Case.cover
#print axioms Kasumi.Evolve.Case.guarantee
#print axioms Kasumi.Evolve.Case.guarantee_moving
