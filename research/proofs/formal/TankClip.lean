import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two phase budgets. Fluxes are volumes divided by a cell volume. -/
noncomputable section
namespace Kasumi.TankClip

def limit (a C b : ℝ) : ℝ :=
  min (min 1 (a/C)) (max (max 0 (1-(1-a)/C)) b)

theorem limiter {a C : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hC : 0 < C) (hc : C ≤ 1) (b : ℝ) :
    0 ≤ limit a C b ∧ limit a C b ≤ 1 ∧
    C*limit a C b ≤ a ∧ C*(1-limit a C b) ≤ 1-a := by
  have hp := div_nonneg ha hC.le
  have hq := div_nonneg (sub_nonneg.mpr hu) hC.le
  have h : 1 - (1-a)/C ≤ a/C := by
    rw [le_div_iff₀ hC, sub_mul, div_mul_cancel₀ _ hC.ne']
    linarith
  have h1 : 1 - (1-a)/C ≤ limit a C b :=
    le_min (le_min (by linarith) h) ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨le_min (le_min zero_le_one hp)
    ((le_max_left _ _).trans (le_max_left _ _)), (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ hC]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · rw [mul_comm, ← le_div_iff₀ hC]
    linarith

variable {I : Type*} [Fintype I]

def out (f : I → I → ℝ) (i : I) : ℝ := ∑ j, f i j
def net (f : I → I → ℝ) (i : I) : ℝ := (∑ j, f j i) - out f i

theorem cancellation (f : I → I → ℝ) : (∑ i, net f i) = 0 := by
  unfold net out
  rw [Finset.sum_sub_distrib, Finset.sum_comm, sub_self]

theorem stock (t r : I → I → ℝ) (a : I → ℝ) (ht : ∀ i j, 0 ≤ t i j)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i j, 0 ≤ r i j ∧ out t i * r i j ≤ a i) (i : I) :
    0 ≤ a i + net (fun j k => t j k * r j k) i := by
  have inbound : 0 ≤ ∑ j, t j i * r j i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ht j i) (hr j i).1
  have left : (∑ j, t i j * r i j) ≤ a i := by
    rcases eq_or_lt_of_le (show 0 ≤ out t i from Finset.sum_nonneg fun j _ => ht i j) with h|h
    · have zero (j : I) : t i j = 0 := by
        have lo := ht i j
        have hi : t i j ≤ out t i := Finset.single_le_sum (f:=t i)
          (fun k _ => ht i k) (Finset.mem_univ j)
        exact le_antisymm (hi.trans h.ge) lo
      simp only [zero, zero_mul, Finset.sum_const_zero]
      exact ha i
    · apply le_of_mul_le_mul_left _ h
      calc
        _ = ∑ j, t i j * (out t i * r i j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (by intros; ring)
        _ ≤ ∑ j, t i j * a i :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr i j).2 (ht i j)
        _ = _ := (Finset.sum_mul ..).symm
  unfold net out
  linarith

def clipped (v : ℝ) := min 1 (max 0 v)

theorem defect {v e : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ 1-v+e) :
    v-clipped v = max 0 (e-(1-v+e)) ∧
    0 ≤ v-clipped v ∧ 2*(v-clipped v) ≤ |e|+e := by
  unfold clipped
  rw [max_eq_right hv]
  have h := le_abs_self e
  have g := neg_le_abs e
  rcases le_total v 1 with h0|h0
  · rw [min_eq_right h0, max_eq_left (by linarith)]
    constructor
    · ring
    constructor <;> linarith
  · rw [min_eq_left h0, max_eq_right (by linarith)]
    constructor
    · ring
    constructor <;> linarith

def fraction (a C b : ℝ) := if 0 < C then limit a C b else a

def transport (a : I → ℝ) (t b : I → I → ℝ) (i : I) :=
  a i + net (fun j k => t j k * fraction (a j) (out t j) (b j k)) i

theorem raw (a : I → ℝ) (t b : I → I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (ht : ∀ i j, 0 ≤ t i j) (hc : ∀ i, out t i ≤ 1) (i : I) :
    0 ≤ transport a t b i ∧ 0 ≤ 1-transport a t b i + net t i := by
  let r (j k : I) := fraction (a j) (out t j) (b j k)
  have budget (j k : I) : 0 ≤ r j k ∧ r j k ≤ 1 ∧ out t j*r j k ≤ a j ∧
      out t j*(1-r j k) ≤ 1-a j := by
    by_cases hp : 0 < out t j
    · simp only [r, fraction, if_pos hp]
      exact limiter (ha j).1 (ha j).2 hp (hc j) _
    · have zero := le_antisymm (not_lt.mp hp)
        (show 0 ≤ out t j from Finset.sum_nonneg fun l _ => ht j l)
      simp only [r, fraction, if_neg hp, zero, zero_mul]
      exact ⟨(ha j).1,(ha j).2,(ha j).1,sub_nonneg.mpr (ha j).2⟩
  refine ⟨stock t r a ht (fun j => (ha j).1)
    (fun j k => ⟨(budget j k).1,(budget j k).2.2.1⟩) i,?_⟩
  have gas := stock t (fun j k => 1-r j k) (fun j => 1-a j) ht
    (fun j => sub_nonneg.mpr (ha j).2)
    (fun j k => ⟨sub_nonneg.mpr (budget j k).2.1,(budget j k).2.2.2⟩) i
  change 0 ≤ 1-(a i + net (fun j k => t j k * r j k) i) + net t i
  simp only [net, out, mul_sub, mul_one, Finset.sum_sub_distrib] at gas ⊢
  linarith

theorem balance (a : I → ℝ) (t b : I → I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (ht : ∀ i j, 0 ≤ t i j) (hc : ∀ i, out t i ≤ 1) :
    let loss := (∑ i, a i) - (∑ i, clipped (transport a t b i))
    0 ≤ loss ∧ 2*loss ≤ ∑ i, |net t i| := by
  have facts (i : I) := (defect (raw a t b ha ht hc i).1 (raw a t b ha ht hc i).2).2
  have eq : (∑ i, transport a t b i) = ∑ i, a i := by
    unfold transport
    rw [Finset.sum_add_distrib, cancellation, add_zero]
  have pos := Finset.sum_nonneg (s:=Finset.univ) fun i _ => (facts i).1
  have bound := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (facts i).2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, eq, Finset.sum_add_distrib, cancellation, add_zero] at bound
  rw [Finset.sum_sub_distrib, eq] at pos
  exact ⟨pos,bound⟩

theorem wet (C b : ℝ) (hc : C ≤ 1) : fraction 1 C b = 1 := by
  unfold fraction
  split_ifs with h
  · have : 1 ≤ 1/C := by rw [le_div_iff₀ h, one_mul]; exact hc
    simp only [limit, sub_self, zero_div, sub_zero, min_eq_left this,
      max_eq_right zero_le_one, min_eq_left (le_max_left (1:ℝ) b)]
  · rfl

theorem sharp (t b : I → I → ℝ) (ht : ∀ i j, 0 ≤ t i j) (hc : ∀ i, out t i ≤ 1) :
    2*((∑ _ : I, (1:ℝ)) - ∑ i, clipped (transport (fun _ => 1) t b i)) = ∑ i, |net t i| := by
  have e (i : I) : transport (fun _ => 1) t b i = 1 + net t i := by
    unfold transport
    simp only [wet _ _ (hc _), mul_one]
  have cell (i : I) : 2*(1-clipped (transport (fun _ => 1) t b i)) = |net t i|-net t i := by
    have h := (raw (fun _ => 1) t b (fun _ => ⟨zero_le_one,le_rfl⟩) ht hc i).1
    rw [e] at h ⊢
    unfold clipped
    rw [max_eq_right h]
    rcases le_total 0 (net t i) with hl|hl
    · rw [abs_of_nonneg hl, min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos hl, min_eq_right (by linarith)]
      ring
  have agg := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => cell i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, cancellation, sub_zero] at agg
  exact agg

/-- Ex post with arbitrary stored water flux, allowing any error in
    donor stock. No hypothesis on how the actual write z was computed. -/
theorem write (v e z : ℝ) :
    let water := max 0 (-v)
    let gas := max 0 (v-1-e)
    let rounding := z-clipped v
    z-v = rounding+water-max 0 (v-1) ∧
    -(max 0 e)-gas+rounding ≤ z-v ∧ z-v ≤ water+rounding := by
  have h : clipped v-v = max 0 (-v) - max 0 (v-1) := by
    unfold clipped
    rcases le_total 0 v with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
      rcases le_total 1 v with hl|hl
      · rw [min_eq_left hl,max_eq_right (by linarith)]
        ring
      · rw [min_eq_right hl,max_eq_left (by linarith)]
        ring
    · rw [max_eq_left h,min_eq_right zero_le_one,max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
  have g : max 0 (v-1) ≤ max 0 e + max 0 (v-1-e) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith [le_max_right (0:ℝ) (v-1-e),le_max_right (0:ℝ) e])
  dsimp
  constructor
  · linarith
  constructor <;> linarith [le_max_left (0:ℝ) (-v),le_max_left (0:ℝ) (v-1)]

theorem measured (a z : I → ℝ) (t f : I → I → ℝ) :
    let v (i : I) := a i + net f i
    let corrected := (∑ i, z i) - (∑ i, a i) - (∑ i, (z i - clipped (v i)));
    - (∑ i, |net t i|)/2 - (∑ i, max 0 (v i-1-net t i)) ≤ corrected ∧
      corrected ≤ ∑ i, max 0 (-v i) := by
  let v (i : I) := a i + net f i
  have veq : (∑ i, v i) = ∑ i, a i := by
    unfold v
    rw [Finset.sum_add_distrib,cancellation,add_zero]
  have hv (i : I) : max 0 (net t i) = (|net t i|+net t i)/2 := by
    rcases le_total 0 (net t i) with h|h
    · rw [max_eq_right h,abs_of_nonneg h]; ring
    · rw [max_eq_left h,abs_of_nonpos h]; ring
  have he : (∑ i, max 0 (net t i)) = (∑ i, |net t i|)/2 := by
    simp only [hv,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,cancellation,add_zero]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (write (v i) (net t i) (z i)).2.1
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (write (v i) (net t i) (z i)).2.2
  have m : (∑ i, (z i - v i)) = (∑ i, z i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, veq]
  rw [m, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, he] at h
  rw [m, Finset.sum_add_distrib] at g
  dsimp only
  unfold v at h g
  constructor <;> linarith only [h,g]

end Kasumi.TankClip
end
#print axioms Kasumi.TankClip.limiter
#print axioms Kasumi.TankClip.cancellation
#print axioms Kasumi.TankClip.stock
#print axioms Kasumi.TankClip.defect
#print axioms Kasumi.TankClip.raw
#print axioms Kasumi.TankClip.balance
#print axioms Kasumi.TankClip.wet
#print axioms Kasumi.TankClip.sharp
#print axioms Kasumi.TankClip.write
#print axioms Kasumi.TankClip.measured
