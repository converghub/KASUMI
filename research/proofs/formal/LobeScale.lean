import LobeHistory

/-! Undo the unit normalization and orientation to produce one physically calibrated power observation. The error bound is independent of a cancellation between large powers. -/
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

def output (a : Range) (N k : ℕ) (q : ℝ) := (-1:ℝ)^N*(a.hi-a.lo)^k*q
def sense (a : Range) (N k : ℕ) := Higher.solo (power N k (a.lo-0))
def margin (a : Range) (N k : ℕ) (e : ℝ) := single (tolerance N k 0 (a.hi-a.lo) e)

theorem label (ha : a.lo<a.hi) (T₀ : Train a) (N k : ℕ) (i : Unit) :
    signal (sense a N k) T₀ i=output a N k (powers (units T₀) k) := by
  have hw := sub_pos.mpr ha
  rw [signal,sense,Higher.solo,power_zero,sub_zero,output,powers,units]
  simp only [testSum,List.map_map]
  change testSum T₀.points (fun x => (-1:ℝ)^N*(x-a.lo)^k)=_ * testSum T₀.points (fun x => (percent a x)^k)
  rw [← test_scale]
  congr 1
  funext v
  rw [mul_assoc,←mul_pow,percent,mul_div_cancel₀ _ hw.ne']

theorem report (ha : a.lo<a.hi) (hk : 0<k)
    (h : |powers (units T₀) k-x|≤N*e) :
    signal (sense a N k) T₀-single (output a N k x) ∈ box (margin a N k e) := by
  intro i
  rw [Pi.sub_apply,label ha,single,margin,single,tolerance,spanPow,zero_add,zero_pow hk.ne',
    sub_zero,output,output,←mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_pow,abs_of_pos (sub_pos.mpr ha),mul_comm _ ((a.hi-a.lo)^k)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr ha.le) _)

theorem accurate_phase (ha : a.lo<a.hi) (hn : 1≤n) (ht : T₀.points.length=n+1)
    (hd : measured d (units T₀) V) :
    signal (sense a (n+1) (n+1)) T₀-
      single (output a (n+1) (n+1) (combine n (decode n)
        (observations (history D₀ g₀ y₀ α L hL T₀ n)) V))∈
        box (margin a (n+1) (n+1) ((lip n:ℝ)*d)) := by
  rw [from_record]
  apply report ha (by omega)
  simpa only [units,List.length_map,ht] using corrected hn hd

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.label
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.report
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.accurate_phase
