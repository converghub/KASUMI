import LobeObservations

/-! Read every required lower coefficient from one time slice of the original phase-pressure history. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}
variable {U V : List ℝ} {F G : ℝ → ℝ} {H A E : ℕ → ℝ}
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {T₀ : Train a} {t₀ : ℝ} {J : List ℝ} {u : History a n}

def units (T₀ : Train a) := T₀.points.map (percent a)
def position (a : Range) := Polynomial.C (a.hi-a.lo)⁻¹ * (X-Polynomial.C a.lo)
def recorded (u : History a n) (i : ℕ) := if h : i<n+1 then u.powers 0 0 ⟨i,h⟩ else 0
def observations (u : History a n) (i : ℕ) :=
  lowerSum i ((position a)^i) (Buried.decode a 0 (recorded u))

theorem measured_history (T₀ : Train a) (hi : i≤n) :
    Buried.decode a 0 (recorded (history D₀ g₀ y₀ α L hL T₀ n)) i=powers T₀.points i := by
  rw [←decoded D₀ g₀ y₀ α T₀ 0 i le_rfl]
  apply decode_depends
  intro j hj
  rw [recorded,dif_pos (by omega)]
  rfl

theorem format (a : Range) (i : ℕ) : ((position a)^i).natDegree≤ i := by
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left i (show (position a).natDegree≤1 from
    (natDegree_C_mul_le ..).trans_eq (natDegree_X_sub_C _))).trans_eq (Nat.mul_one _)

theorem unit_power (T₀ : Train a) (i : ℕ) :
    powers (units T₀) i=lowerSum i ((position a)^i) (powers T₀.points) := by
  have hh : (fun x => ((position a)^i).eval x)=(fun x => (percent a x)^i) := by
    ext x
    simp only [position,eval_pow,eval_mul,eval_sub,eval_X,eval_C,percent,div_eq_mul_inv,mul_comm]
  rw [lowerSum,←Moment.eval_sum T₀.points _ (format a i),hh]
  simp only [powers,units,testSum,List.map_map,Function.comp_def]

theorem normalized (T₀ : Train a) (hi : i≤n) :
    observations (history D₀ g₀ y₀ α L hL T₀ n) i=powers (units T₀) i := by
  rw [unit_power,observations,lowerSum,lowerSum]
  exact Finset.sum_congr rfl fun j hj => congrArg (_*·)
    (measured_history D₀ g₀ y₀ α L hL T₀ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hi))

theorem from_record (T₀ : Train a) (n : ℕ) (V : List ℝ) :
    combine n (decode n) (observations (history D₀ g₀ y₀ α L hL T₀ n)) V=
    combine n (decode n) (powers (units T₀)) V := by
  unfold combine lowerSum
  exact congrArg (_-·) (Finset.sum_congr rfl fun j hj =>
    congrArg (_*·) (normalized D₀ g₀ y₀ α L hL T₀ (Nat.le_of_lt_succ (mem_range.mp hj))))

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.measured_history
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.format
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.unit_power
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.normalized
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.from_record
