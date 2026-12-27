import CompactGrid

/-! Precompute all shifted power coefficients once. Redundant channels and pure powers require no Horner loop. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
open PressureScan

def horner (W : ℕ → ℚ) (d : ℚ) : ℕ → ℕ → ℚ
  | 0,_ => 0
  | k+1,j => d*horner W d k (j+1)+W j

def plan (N : ℕ) (c : Channel ℚ) : Held (ℚ → ℚ) :=
  if c.degree<N then ⟨fun _ => 0,0⟩
  else if c.shift=0 then
    let a := (coefficient N c.degree:ℚ)
    ⟨fun x => a*x^c.degree,1⟩
  else
    let W := memo (c.degree+1) (gain N c.degree c.shift)
    ⟨fun x => horner W.get x (c.degree+1) 0,c.degree+1⟩

def scans (N : ℕ) (P : Fin m → Channel ℚ) := cache (fun i => plan N (P i))
def accept (N : ℕ) (b : ℚ) (P : Fin m → Channel ℚ)
    (F : Held (Fin m → Held (ℚ → ℚ))) (u : ℚ) :=
  let x := expand N b u
  decide (∀ i, (F.get i).get x ≤ 2*(P i).error)

theorem horner_real (W : ℕ → ℚ) (d : ℚ) (k j : ℕ) :
    (horner W d k j:ℝ)=Ray.polynomialAt W k j (d:ℝ) := by
  induction k generalizing j with
  | zero => simp [horner,Ray.polynomialAt]
  | succ k ih => rw [horner,Rat.cast_add,Rat.cast_mul,ih,Ray.shift_series]

theorem pure (N k : ℕ) (x : ℝ) : sense N k 0 x=(coefficient N k:ℝ)*x^k := by
  rw [sense,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr <| Nat.lt_succ_self _),top]
  intro i hi he
  have hh := Finset.mem_range.mp hi
  rw [gain,zero_pow (by omega : k-i≠0),mul_zero,zero_mul,zero_mul]

theorem planned (N : ℕ) (c : Channel ℚ) (d : ℚ) :
    ((plan N c).get d:ℝ)=sense N c.degree (c.shift:ℝ) (d:ℝ) := by
  rw [plan];split
  · rw [blind ‹_›];simp
  split
  · rw [‹c.shift=0›,Rat.cast_zero,pure]
    simp
  simp only [memo_eq,horner_real,Ray.polynomialAt,Nat.add_zero,rational_gain,sense]

theorem cast_expand (N : ℕ) (b d : ℚ) : (expand (R:=ℚ) N b d:ℝ)=expand N (b:ℝ) (d:ℝ) := by
  simp [expand,lens]

theorem cast_shrink (N : ℕ) (b d : ℚ) : (shrink (R:=ℚ) N b d:ℝ)=shrink N (b:ℝ) (d:ℝ) := by
  simp [shrink,lens]

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.horner_real
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.pure
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.planned
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.cast_expand
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.cast_shrink
