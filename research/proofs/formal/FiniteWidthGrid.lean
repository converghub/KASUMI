import FiniteWidthMirror

/-! Interlaced extrema and zeros of the normalized jump. Adjacent extrema have opposite signs. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def angle (n : ℕ) (t : ℝ) := t*π/n
def gate (n : ℕ) (i : ℕ) := (1-cos (angle n i))/2
def hollow (n : ℕ) (i : ℕ) := (1-cos (angle n (i+1/2)))/2
def node (n : ℕ) (r : ℝ) (i : ℕ) := gate n i/r
def root (n : ℕ) (r : ℝ) (i : ℕ) := hollow n i/r

theorem gate_zero (n : ℕ) : gate n 0=0 := by simp [gate,angle]

theorem gate_last (hn : 1≤n) : gate n n=1 := by
  have h : angle n n=π := by unfold angle;field_simp
  rw [gate,h,cos_pi]
  norm_num

theorem node_zero (n : ℕ) (r : ℝ) : node n r 0=0 := by rw [node,gate_zero,zero_div]
theorem node_last (hn : 1≤n) (r : ℝ) : node n r n=1/r := by rw [node,gate_last hn]

theorem angle_mul (hn : 1≤n) (x : ℝ) : n*angle n x=x*π := by
  unfold angle
  field_simp

theorem hit (hn : 1≤n) (hr : 0<r) (i : ℕ) :
    (target n r).eval (node n r i)=sign i := by
  rw [target_cos n (θ:=angle n i) (by rw [node,mul_div_cancel₀ _ hr.ne'];rfl),
    angle_mul hn]
  simpa [sign] using cos_add_nat_mul_pi 0 i

theorem hole (hn : 1≤n) (hr : 0<r) (i : ℕ) :
    (target n r).eval (root n r i)=0 := by
  rw [target_cos n (θ:=angle n (i+1/2)) (by rw [root,mul_div_cancel₀ _ hr.ne'];rfl),
    angle_mul hn,show ((i:ℝ)+1/2)*π=π/2+i*π by ring,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]

theorem angle_inc (hn : 1≤n) (h : x<y) : angle n x<angle n y :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h pi_pos) (by positivity)

theorem angle_pi (hn : 1≤n) (h : x≤n) : angle n x≤π := by
  rw [angle,div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm π]
  exact mul_le_mul_of_nonneg_right h pi_pos.le

theorem gate_inc (h : i<j) (hj : j≤n) : gate n i<gate n j := by
  have hn : 1≤n := by omega
  have h₁ := angle_inc hn (show (i:ℝ)<j by exact_mod_cast h)
  have h₂ := angle_pi hn (show (j:ℝ)≤n by exact_mod_cast hj)
  have h₃ := cos_lt_cos_of_nonneg_of_le_pi (by unfold angle;positivity) h₂ h₁
  unfold gate;linarith

theorem node_inc (hr : 0<r) (h : i<j) (hj : j≤n) : node n r i<node n r j :=
  div_lt_div_of_pos_right (gate_inc h hj) hr

theorem node_inside (hn : 1≤n) (hr : 0<r) (hi : i≤n) :
    node n r i∈Icc (0:ℝ) (1/r) := by
  constructor
  · cases i with
    | zero => rw [node_zero]
    | succ i => exact (node_zero n r).symm.trans_le (node_inc hr (Nat.succ_pos _) hi).le
  rcases hi.eq_or_lt with rfl|h
  · rw [node_last hn]
  exact (node_inc hr h le_rfl).le.trans_eq (node_last hn _)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gate_zero
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gate_last
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.node_zero
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.node_last
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.angle_mul
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.hit
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.hole
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.angle_inc
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.angle_pi
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gate_inc
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.node_inc
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.node_inside
