import GrainExchangeDiagonal

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Rounding lemmas for positive scale L, including L = 2^22. The ceiling
statements apply to the specified real inputs. Evaluating a product in
floating point before the ceiling requires covering that separate error. -/

def up (L x : ℝ) := (⌈L*x⌉ : ℤ) / L
def Nearest (t : ℝ) (n : ℤ) := ∀ j : ℤ, |(n : ℝ) - t| ≤ |(j : ℝ) - t|

theorem up_bounds {L : ℝ} (hL : 0 < L) (x : ℝ) :
    x ≤ up L x ∧ up L x < x + 1/L := by
  rw [up,le_div_iff₀ hL,div_lt_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne',mul_comm x L]
  exact ⟨Int.le_ceil _,Int.ceil_lt_add_one _⟩

theorem up_sparse {L : ℝ} (hL : 0 < L) (x : ℝ) :
    up L x ≤ x + (if x = 0 then 0 else 1/L) := by
  by_cases hx : x=0
  · simp [up,hx]
  · rw [if_neg hx]
    exact (up_bounds hL x).2.le

theorem nearest_half (x : ℝ) (n : ℤ) (h : Nearest x n) :
    |(n : ℝ)-x| ≤ 1/2 := by
  apply (h ⌊x+1/2⌋).trans
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

theorem nearest_error {L y x e : ℝ} (hL : 0 < L) (n : ℤ)
    (h : Nearest (L*y) n) (he : |y-x| ≤ e) :
    |(n : ℝ)/L - x| ≤ 1/(2*L) + e := by
  refine (abs_sub_le _ y x).trans (add_le_add ?_ he)
  rw [div_sub' hL.ne',abs_div,abs_of_pos hL,div_le_iff₀ hL]
  have hk : 1/(2*L)*L = 1/2 := by field_simp; ring
  rw [hk]
  exact nearest_half _ _ h

theorem up_for_cover {L x y e : ℝ} (hL : 0 < L) (he : |y-x| ≤ e) :
    x ≤ up L (y+e) := by
  refine le_trans ?_ (up_bounds hL _).1
  linarith only [(abs_le.mp he).1]

def upLoad (L : ℝ) (i : C) :=
  ∑ q, up L (weights a.map (nodeMass a.body) i q)
def extraLoad (L : ℝ) (i : C) :=
  ∑ q, if weights a.map (nodeMass a.body) i q=0 then 0 else 1/L
def charged (r : C → ℝ) (q : Point B) :=
  1 + ∑ i, a.map.w i q * (r i / a.cell i)

theorem ceil_load {L : ℝ} (hL : 0 < L) (i : C) :
    load a.map (nodeMass a.body) i ≤ upLoad a L i ∧
    upLoad a L i ≤ load a.map (nodeMass a.body) i + extraLoad a L i := by
  rw [load,upLoad,extraLoad,← sum_add_distrib]
  exact ⟨sum_le_sum fun _ _ => (up_bounds hL _).1,sum_le_sum fun _ _ => up_sparse hL _⟩

omit [Fintype B] in
theorem charged_mono {r t : C → ℝ} (h : ∀ i, r i ≤ t i) (q : Point B) :
    charged a r q ≤ charged a t q := by
  unfold charged
  exact add_le_add_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h i) (a.pos i).le)
      (a.map.nonneg i q)) _

theorem charged_ge {r : C → ℝ} (h : ∀ i, load a.map (nodeMass a.body) i ≤ r i)
    (q : Point B) : factor a q ≤ charged a r q :=
  charged_mono a h q

theorem up_diagonal {L : ℝ} (hL : 0 < L) (q : Point B) :
    factor a q ≤ charged a (upLoad a L) q ∧
    charged a (upLoad a L) q ≤ factor a q +
      ∑ i, a.map.w i q * (extraLoad a L i / a.cell i) := by
  refine ⟨charged_ge a (fun i => (ceil_load a hL i).1) q, ?_⟩
  refine (charged_mono a (fun i => (ceil_load a hL i).2) q).trans ?_
  simp only [charged,add_div,mul_add,sum_add_distrib,factor,diagonal,crowd,add_assoc]
  exact le_rfl

theorem upward_floor (hc : Closed a.grid u) {L : ℝ} (hL : 0 < L)
    {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ 2) :
    let d := charged a (upLoad a L)
    0 ≤ floorPay a u z d θ ∧
    floorPay a u z d θ ≤ reduction a u z (trial a u z d θ) := by
  have h (q) := (up_diagonal a hL q).1
  exact ⟨trial_floor_nn a u z _ (fun q => (factor_pos a q).trans_le (h q)) hl hu,
    trial_lower a u z hc _ h θ⟩

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.up_bounds
#print axioms Kasumi.GrainExchange.up_sparse
#print axioms Kasumi.GrainExchange.nearest_half
#print axioms Kasumi.GrainExchange.nearest_error
#print axioms Kasumi.GrainExchange.up_for_cover
#print axioms Kasumi.GrainExchange.ceil_load
#print axioms Kasumi.GrainExchange.charged_mono
#print axioms Kasumi.GrainExchange.charged_ge
#print axioms Kasumi.GrainExchange.up_diagonal
#print axioms Kasumi.GrainExchange.upward_floor
