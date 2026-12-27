import RayDecide

/-! Nonnegative rational matrices with a common positive eigenvector. Nonnegative polynomial combinations retain the eigenvector. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}

structure Mode (A : Mat ℚ n) (v : Vec ℝ n) (x : ℝ) : Prop where
  good : Good A
  act : ∀ i, action A v i=x*v i

theorem result (h : Mode A v x) (hn : 0<n) (hv : ∀ i, 0<v i) (r : ℚ) :
    Rel (decideRows r n A) x (r:ℝ) := by
  have he (s : Ordering) (hs : Rel s x (r:ℝ)) : decideRows r n A=s := by
    refine exact_decision hn h.good hv (fun i => ?_)
    rw [err,h.act,←sub_mul]
    exact mul hs (hv i)
  rcases lt_trichotomy x (r:ℝ) with h₁|h₁|h₁
  · rwa [he .lt (less.mpr h₁),less]
  · rwa [he .eq (equal.mpr h₁),equal]
  rwa [he .gt (greater.mpr h₁),greater]

def scalar (n : ℕ) (c : ℚ) : Mat ℚ n := fun i j => if j=i then c else 0
def prod (A B : Mat ℚ n) : Mat ℚ n := fun i j => ∑ k, A i k*B k j
def blend (A : Mat ℚ n) (c : ℚ) : Mat ℚ n := fun i j => A i j + scalar n c i j

theorem diagonal (v : Vec ℝ n) (hc : 0≤c) : Mode (scalar n c) v (c:ℝ) := by
  constructor
  · intro i j;unfold scalar;split <;> simp [hc]
  intro i
  simp [action,scalar,ite_mul,apply_ite (Rat.cast (K:=ℝ))]

theorem shift (h : Mode A v x) (hc : 0≤c) : Mode (blend A c) v (x+(c:ℝ)) := by
  have hg := diagonal v hc
  refine ⟨fun i j => add_nonneg (h.good i j) (hg.good i j),fun i => ?_⟩
  simp only [action,blend,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  rw [←h.act,←hg.act]
  rfl

theorem times (h : Mode A v x) (g : Mode B v y) : Mode (prod A B) v (x*y) := by
  refine ⟨fun i j => Finset.sum_nonneg (fun k _ =>
    mul_nonneg (h.good i k) (g.good k j)),fun i => ?_⟩
  simp only [action,prod,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  change ∑ k, (A i k:ℝ)*action B v k=_
  simp_rw [g.act,mul_left_comm (A i _ : ℝ) y,←Finset.mul_sum]
  change y*action A v i=_
  rw [h.act]; ring

end Kasumi.Ray
#print axioms Kasumi.Ray.result
#print axioms Kasumi.Ray.diagonal
#print axioms Kasumi.Ray.shift
#print axioms Kasumi.Ray.times
