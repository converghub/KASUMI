import PhaseAffine

/-! Co-located phases. K_ij weights a linear resistance to slip.
Forces are positive in the resistance convention, i.e. m_i v'_i = -F_i.
Each phase receives half the loss on each incident pair. The diagonal
of K is immaterial. Temperature dependence is frozen at the event. -/
noncomputable section
namespace Kasumi.PhaseDrag
open Finset PhaseAffine

variable {I A : Type*} [Fintype I] [Fintype A]

def Symm (k : I → I → ℝ) := ∀ i j, k i j = k j i
def Law (k : I → I → ℝ) := Symm k ∧ ∀ i j, 0 ≤ k i j
def lap (k : I → I → ℝ) (x : I → ℝ) (i : I) := ∑ j, k i j*(x i-x j)
def force (v : I → A → ℝ) (k : I → I → ℝ) (i : I) (a : A) :=
  lap k (fun j => v j a) i
def sq (v : I → A → ℝ) (i : I) := ∑ a, (v i a)^2
def dist2 (v : I → A → ℝ) (i j : I) := ∑ a, (v i a-v j a)^2
def heat (v : I → A → ℝ) (k : I → I → ℝ) (i : I) :=
  (∑ j, k i j * dist2 v i j)/2
def rate (v : I → A → ℝ) (b : I → ℝ) (k : I → I → ℝ) := dot b (heat v k)

variable (v : I → A → ℝ) {k l : I → I → ℝ}

theorem nonnegative (hk : Law k) (i : I) : 0 ≤ heat v k i :=
  div_nonneg (sum_nonneg fun j _ => mul_nonneg (hk.2 i j)
    (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)

theorem rate_nonneg (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hk : Law k) :
    0 ≤ rate v b k :=
  sum_nonneg fun i _ => mul_nonneg (hb i) (nonnegative v hk i)

theorem balanced_force (hk : Symm k) (x : I → ℝ) : (∑ i, lap k x i) = 0 := by
  unfold lap
  have h : (∑ i, ∑ j, k i j*(x i-x j)) = -(∑ i, ∑ j, k i j*(x i-x j)) := by
    conv_lhs => rw [sum_comm]
    simp only [←sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hk j i]
    ring
  linarith only [h]

theorem self_adjoint (hk : Symm k) (x y : I → ℝ) : dot x (lap k y) = dot y (lap k x) := by
  unfold dot lap
  simp only [mul_sum]
  rw [←sub_eq_zero,←sum_sub_distrib]
  let h := fun i j => x i*(k i j*(y i-y j))-y i*(k i j*(x i-x j))
  simp only [←sum_sub_distrib]
  change (∑ i, ∑ j, h i j) = 0
  have he : (∑ i, ∑ j, h i j) = -(∑ i, ∑ j, h i j) := by
    conv_lhs => rw [sum_comm]
    simp only [←sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold h
    rw [hk j i]
    ring
  linarith only [he]

theorem local_power (k : I → I → ℝ) (i : I) :
    heat v k i = dot (v i) (force v k i) - lap k (sq v) i / 2 := by
  unfold heat dist2 dot force lap sq
  simp only [mul_sum]
  rw [sum_comm (f:=fun a j => v i a*(k i j*(v i a-v j a)))]
  simp only [←sum_sub_distrib, mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

theorem work (hk : Symm k) :
    (∑ i, heat v k i) = ∑ i, dot (v i) (force v k i) := by
  simp_rw [local_power]
  simp only [sum_sub_distrib,div_eq_mul_inv,←sum_mul,balanced_force hk,zero_mul,sub_zero]

theorem equal_total (hk : Symm k) (hl : Symm l) (h : force v k = force v l) :
    (∑ i, heat v k i) = ∑ i, heat v l i := by
  rw [work v hk,work v hl,h]

theorem energy_form (b : I → ℝ) (k : I → I → ℝ) :
    rate v b k = (∑ i, b i * dot (v i) (force v k i)) - dot b (lap k (sq v))/2 := by
  unfold rate
  rw [dot]
  conv_rhs => arg 2; rw [dot,div_eq_mul_inv,sum_mul]
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [local_power]
  ring

theorem affine_lap {x : I → ℝ} (hx : affine v x) (hf : force v k = force v l) :
    lap k x = lap l x := by
  obtain ⟨d,w,hw⟩ := hx
  have eq (c : I → I → ℝ) (i : I) : lap c x i = dot w (force v c i) := by
    unfold lap force dot
    simp only [hw, dot, add_sub_add_left_eq_sub,←sum_sub_distrib,mul_sum,lap]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
    ring
  funext i
  rw [eq,eq,hf]

theorem sufficient (b : I → ℝ) (h : affine v b ∨ affine v (sq v))
    (hk : Symm k) (hl : Symm l) (hf : force v k = force v l) :
    rate v b k = rate v b l := by
  rw [energy_form,energy_form,hf]
  rcases h with hb|hq
  · rw [self_adjoint hk,self_adjoint hl,affine_lap v hb hf]
  rw [affine_lap v hq hf]

theorem translate (c : A → ℝ) (k : I → I → ℝ) :
    let u := fun i a => v i a + c a
    force u k = force v k ∧ heat u k = heat v k := by
  constructor
  · funext i a; simp [force,lap]
  funext i; simp [heat,dist2]

end Kasumi.PhaseDrag
#print axioms Kasumi.PhaseDrag.nonnegative
#print axioms Kasumi.PhaseDrag.rate_nonneg
#print axioms Kasumi.PhaseDrag.balanced_force
#print axioms Kasumi.PhaseDrag.self_adjoint
#print axioms Kasumi.PhaseDrag.local_power
#print axioms Kasumi.PhaseDrag.work
#print axioms Kasumi.PhaseDrag.equal_total
#print axioms Kasumi.PhaseDrag.energy_form
#print axioms Kasumi.PhaseDrag.affine_lap
#print axioms Kasumi.PhaseDrag.sufficient
#print axioms Kasumi.PhaseDrag.translate
