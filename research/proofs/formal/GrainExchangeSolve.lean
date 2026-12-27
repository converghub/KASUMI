import GrainExchangeKrylov

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Exact slip removal for arbitrary overlap. No rank or consistency
assumption on the stencils is needed. Any positive diagonal is allowed,
including a load overestimate. The CG residual is the scaled current slip. -/

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (x : Impulses B)
def seed := drive a u z d - act a d x
def index := grade (act a d) (seed a u z d x)
def iterate (n : ℕ) := solve (form a d) (act a d) (drive a u z d) x n
def stick := iterate a u z d x (index a u z d x)

def stuck (J : Impulses B) :=
  misfit a (faceNext a.grid a.cell u (spread a.map J)) (grainNext a.body z J) = 0

theorem seed_current :
    seed a u z d x = drive a (faceNext a.grid a.cell u (spread a.map x))
      (grainNext a.body z x) d := by
  rw [seed,drive,drive,slip_update,map_sub]
  rfl

theorem stuck_iff (J : Impulses B) : stuck a u z J ↔ gram a J = misfit a u z := by
  rw [stuck,slip_update,sub_eq_zero,eq_comm]

variable (hd : ∀ q, 0 < d q) (hc : Closed a.grid u)
include hd hc

theorem null_orthogonal (J : Impulses B) (h : act a d J = 0) :
    cyclic (act a d) (seed a u z d x) ≤ LinearMap.ker (form a d J) := by
  apply contained
  · intro y _
    rw [LinearMap.mem_ker,act_symmetric _ _ _ _ hd,h,map_zero]
  · rw [LinearMap.mem_ker,seed,map_sub,act_compatible _ _ _ _ _ hd hc h,
      act_symmetric _ _ _ _ hd,h,map_zero,sub_zero]

theorem cyclic_positive (J : Impulses B) (h : J ∈ cyclic (act a d) (seed a u z d x))
    (hj : J ≠ 0) : 0 < form a d J (act a d J) := by
  rw [form_apply _ _ _ _ hd]
  refine lt_of_le_of_ne (gram_nn _ _) ?_
  intro hz
  have hk := (act_null a d J hd).mpr ((gram_zero _ _).mp hz.symm)
  have he := null_orthogonal a u z d x hd hc J hk h
  exact (form_pos a d J hd hj).ne (LinearMap.mem_ker.mp he).symm

theorem slip_cg_iff (n : ℕ) :
    stuck a u z (iterate a u z d x n) ↔ index a u z d x ≤ n := by
  rw [stuck_iff,← act_solve a u z d _ hd]
  exact grade_exact _ _ _ _ (form_symmetry a d) (fun J => form_pos a d J hd)
    (fun J K => act_symmetric a d J K hd) (cyclic_positive a u z d x hd hc) n

theorem slip_full_iff (n : ℕ) (f : Impulses B → ℝ) (fz : f 0 = 0)
    (fp : ∀ y, y ≠ 0 → 0 < f y) :
    let best := Minimizes (act a d) (drive a u z d) x n f
    ((∃ y, best y) ∧ (∀ y, best y → stuck a u z (x+y))) ↔ index a u z d x ≤ n := by
  dsimp only
  simp only [stuck_iff,← act_solve a u z d _ hd]
  exact restricted_minimum _ _ _ _ (cyclic_positive a u z d x hd hc) n f fz fp

theorem slip_no_breakdown (n : ℕ) :
    let s := run (form a d) (act a d) (drive a u z d) x n
    s.r ≠ 0 → 0 < form a d s.p (act a d s.p) ∧ 0 < form a d s.r s.r ∧
      0 < alpha (form a d) (act a d) s :=
  grade_safe _ _ _ _ (form_symmetry a d) (fun J => form_pos a d J hd)
    (fun J K => act_symmetric a d J K hd) (cyclic_positive a u z d x hd hc) n

theorem index_rank :
    index a u z d x ≤ finrank ℝ (LinearMap.range (act a d)) :=
  grade_rank _ _ _ _ (form_symmetry a d) (fun J => form_pos a d J hd)
    (fun J K => act_symmetric a d J K hd) (cyclic_positive a u z d x hd hc)

theorem solved : stuck a u z (stick a u z d x) :=
  (slip_cg_iff a u z d x hd hc _).mpr le_rfl

theorem projected_loss :
    let J := stick a u z d x
    reduction a u z J = totalK a (faceKick a J) (bodyKick a J) := by
  have he := (stuck_iff _ _ _ _).mp (solved a u z d x hd hc)
  dsimp only
  rw [energy_objective _ _ _ _ hc,← gram_kinetic,← he]
  ring

theorem projected_optimal (J : Impulses B) :
    let K := stick a u z d x
    reduction a u z K - reduction a u z J = totalK a (faceKick a (J-K)) (bodyKick a (J-K)) := by
  dsimp only
  rw [no_slip_best _ _ _ _ _ hc ((stuck_iff _ _ _ _).mp (solved a u z d x hd hc)),gram_kinetic]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.seed_current
#print axioms Kasumi.GrainExchange.stuck_iff
#print axioms Kasumi.GrainExchange.null_orthogonal
#print axioms Kasumi.GrainExchange.cyclic_positive
#print axioms Kasumi.GrainExchange.slip_cg_iff
#print axioms Kasumi.GrainExchange.slip_full_iff
#print axioms Kasumi.GrainExchange.slip_no_breakdown
#print axioms Kasumi.GrainExchange.index_rank
#print axioms Kasumi.GrainExchange.solved
#print axioms Kasumi.GrainExchange.projected_loss
#print axioms Kasumi.GrainExchange.projected_optimal
