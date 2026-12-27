import GrainExchangeDilation

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Exact global line search for an arbitrary pair of arrays. A zero
quadratic cost forces zero work. The zero step then suffices, as expressed
by totalized division in the definitions. -/

variable (J : Point B → V) (p : C → V)

def bestStep := impulseWork a u z J p / exchangeCost a J p
def bestDrop := (impulseWork a u z J p)^2 / exchangeCost a J p
def along (t : ℝ) := dropK a u z (t • J) (t • p)

theorem cost_active (hc : Closed a.grid u) (hw : impulseWork a u z J p ≠ 0) :
    0 < exchangeCost a J p :=
  lt_of_le_of_ne (exchange_cost_nn a J p) fun h => hw (null_work a u z J p hc h.symm)

theorem line_square (hc : Closed a.grid u) (t : ℝ) :
    along a u z J p t = bestDrop a u z J p -
      exchangeCost a J p * (t - bestStep a u z J p)^2 := by
  rw [along,loss_curve _ _ _ _ _ _ hc,bestDrop,bestStep]
  by_cases h : exchangeCost a J p = 0
  · simp [h,null_work a u z J p hc h]
  · field_simp
    ring

theorem line_attained (hc : Closed a.grid u) :
    along a u z J p (bestStep a u z J p) = bestDrop a u z J p := by
  simp [line_square _ _ _ _ _ hc]

theorem line_zero (hc : Closed a.grid u) (h : exchangeCost a J p = 0) (t : ℝ) :
    along a u z J p t = 0 := by
  simp [line_square _ _ _ _ _ hc,bestDrop,h]

theorem line_best (hc : Closed a.grid u) (t : ℝ) :
    along a u z J p t ≤ along a u z J p (bestStep a u z J p) := by
  rw [line_attained _ _ _ _ _ hc,line_square _ _ _ _ _ hc]
  exact sub_le_self _ (mul_nonneg (exchange_cost_nn _ _ _) (sq_nonneg _))

theorem line_unique (hc : Closed a.grid u) (h : 0 < exchangeCost a J p) (t : ℝ) :
    along a u z J p t = bestDrop a u z J p ↔ t = bestStep a u z J p := by
  rw [line_square _ _ _ _ _ hc]
  simp [h.ne',sub_eq_zero]

theorem line_interval (hc : Closed a.grid u) (hw : 0 < impulseWork a u z J p) (t : ℝ) :
    0 ≤ along a u z J p t ↔ 0 ≤ t ∧ t ≤ 2 * bestStep a u z J p := by
  have h := cost_active a u z J p hc hw.ne'
  rw [along,loss_curve _ _ _ _ _ _ hc,bestStep,← mul_div_assoc,le_div_iff₀ h,
    show 2*t*impulseWork a u z J p-t^2*exchangeCost a J p =
      t*(2*impulseWork a u z J p - t*exchangeCost a J p) by ring]
  constructor
  · intro ht
    rcases mul_nonneg_iff.mp ht with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · exact ⟨ht,sub_nonneg.mp hh⟩
    · linarith only [hh,mul_nonpos_of_nonpos_of_nonneg ht h.le,hw]
  · rintro ⟨ht,hh⟩
    exact mul_nonneg ht (sub_nonneg.mpr hh)

theorem line_global_bound (hc : Closed a.grid u) :
    0 ≤ bestDrop a u z J p ∧ bestDrop a u z J p ≤ totalK a u z := by
  refine ⟨div_nonneg (sq_nonneg _) (exchange_cost_nn _ _ _),?_⟩
  rw [← line_attained _ _ _ _ _ hc,along,dropK]
  exact sub_le_self _ (total_nonnegative _ _ _)

theorem work_cauchy (hc : Closed a.grid u) :
    (impulseWork a u z J p)^2 ≤ totalK a u z * exchangeCost a J p := by
  by_cases h : impulseWork a u z J p = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (total_nonnegative _ _ _) (exchange_cost_nn _ _ _)
  exact (div_le_iff₀ (cost_active a u z J p hc h)).mp (line_global_bound a u z J p hc).2

/- A binary accept-or-reject rule does not require rescaling the entries
of a fixed-point packet. It also preserves the original integer balance. -/

def admissible := exchangeCost a J p ≤ 2 * impulseWork a u z J p

theorem admissible_iff (hc : Closed a.grid u) :
    admissible a u z J p ↔ 0 ≤ dropK a u z J p := by
  rw [direct_loss _ _ _ _ _ hc,sub_nonneg]
  rfl

theorem guarded (hc : Closed a.grid u) (A : C → Point B → V) :
    let T := if exchangeCost a (columnSum A) (rowSum A) ≤
        2*impulseWork a u z (columnSum A) (rowSum A) then A else 0
    0 ≤ depositLoss a u z T ∧ linearDrift a u z (columnSum T) (rowSum T) = 0 := by
  refine ⟨?_,deposit_conserved _ _ _ _⟩
  dsimp only
  split
  · exact (admissible_iff _ _ _ _ _ hc).mp (by assumption)
  · have h0 := loss_curve a u z (columnSum A) (rowSum A) 0 hc
    simp only [zero_smul,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at h0
    have hr : rowSum (0 : C → Point B → V) = 0 := by funext i; simp [rowSum]
    have hs : columnSum (0 : C → Point B → V) = 0 := by funext q; simp [columnSum]
    rw [depositLoss,hr,hs,h0]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.cost_active
#print axioms Kasumi.GrainExchange.line_square
#print axioms Kasumi.GrainExchange.line_attained
#print axioms Kasumi.GrainExchange.line_zero
#print axioms Kasumi.GrainExchange.line_best
#print axioms Kasumi.GrainExchange.line_unique
#print axioms Kasumi.GrainExchange.line_interval
#print axioms Kasumi.GrainExchange.line_global_bound
#print axioms Kasumi.GrainExchange.work_cauchy
#print axioms Kasumi.GrainExchange.admissible_iff
#print axioms Kasumi.GrainExchange.guarded
