import TransferDecision

/-! A total rational three-way comparison for the six-output radius at any nonnegative rational time. Equality requires no stopping tolerance. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}
variable {q : ι → Channel ℝ}
variable {B₀ r₀ d₀ e₀ : ℚ}
variable {m : ℕ} {P : Fin m → Channel ℚ}
open Ray

def gapOrder (n : ℕ) (B D r : ℚ) (P : Fin m → Channel ℚ) : Ordering :=
  let cap := heatGap (n+1) B D
  if r<0 then .gt
  else if cap<r then .lt
  else verdict (n+1) r cap P (PressureScan.cache (compareSet n B r P)).get

def heatOrder (n : ℕ) (B D t r : ℚ) (P : Fin m → Channel ℚ) : Ordering :=
  if t=0 then Ray.cmp 0 r else gapOrder n B D (r/(32*t)) P

theorem gap_exact (hn : 2≤n+1) (hB : (B₀:ℝ)=base a) (hD : (d₀:ℝ)=depthOf a)
    (h : Valid (liftAll P)) (r : ℚ) :
    Rel (gapOrder n B₀ d₀ r P) (axis a (n+1) (point a (n+1) (liftAll P))) (r:ℝ) := by
  have hc : (heatGap (R:=ℚ) (n+1) B₀ d₀:ℝ)=splitRate a (n+1) := by
    rw [rational_gap,hB,hD,exact_gap hn]
  have hh := both_ends hn (available h hn a)
  unfold gapOrder
  dsimp only
  split
  · rename_i hr
    exact greater.mpr ((show (r:ℝ)<0 by exact_mod_cast hr).trans_le hh.1)
  rename_i hr
  split
  · rename_i hu
    exact less.mpr (hh.2.trans_lt (hc.symm.trans_lt (by exact_mod_cast hu)))
  rename_i hu
  obtain ⟨v,hv,_⟩ := unique_depth hn
    (show 0≤(r:ℝ) by exact_mod_cast not_lt.mp hr)
    (show (r:ℝ)≤splitRate a (n+1) by rw [←hc];exact_mod_cast not_lt.mp hu)
  rw [PressureScan.cache_eq]
  exact decision hn h hv.1 hv.2.symm hc (all_exact hn hB h hv.1 hv.2.symm)

theorem exact (hn : 2≤n+1) (hB : (B₀:ℝ)=base a) (hD : (d₀:ℝ)=depthOf a)
    (h : Valid (liftAll P)) {t : ℚ} (ht : 0≤t) (r : ℚ) :
    Rel (heatOrder n B₀ d₀ t r P) (radius a (n+1) (liftAll P) (t:ℝ)) (r:ℝ) := by
  rw [heatOrder,scaled]
  split
  · rename_i hz
    rw [hz,Rat.cast_zero,mul_zero,zero_mul]
    simpa only [Rat.cast_zero] using Ray.compare_real 0 r
  rename_i hz
  have hp : (0:ℝ)<t := by exact_mod_cast lt_of_le_of_ne ht (Ne.symm hz)
  have hh := gap_exact hn hB hD h (r/(32*t))
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] at hh
  apply Ray.exchange hh
  · rw [lt_div_iff₀ (by positivity),mul_comm]
  rw [le_div_iff₀ (by positivity),mul_comm]

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.gap_exact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.exact
