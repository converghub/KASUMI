import ConditionFull
import ConditionExactGap

/-! A decision at an exact rational error threshold. The output compares the true conditional minimax radius, including the zero-time and negative-threshold cases. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

def amount (o : PressureScan.Data) := 64*o.t*newtonRow o (o.n-1)
def Admitted (o : PressureScan.Data) (P : List Device) :=
  GapInput (matrices o) (tests o P) (limitsQ o)

def compareRisk (o : PressureScan.Data) (P : List Device) (R : ℚ) (s : ℕ)
    (h : Admitted o P) : Decision :=
  if hR : R<0 then ⟨.gt,0⟩
  else if hv : 0<amount o then
    gap (matrices o) (tests o P) (limitsQ o) (2*R/amount o) s h
      (div_nonneg (mul_nonneg (by norm_num) (not_lt.mp hR)) hv.le)
  else if R=0 then ⟨.eq,0⟩ else ⟨.lt,0⟩

theorem admitted (hr : compute o P grid η=some r) (hy : r.finding.yes=true) :
    Admitted o P := by
  obtain ⟨rfl,a,h⟩ := built hr
  refine ⟨oriented h.base h.sensors,(verdict (oriented h.base h.sensors) _ _ _).mp hy,?_⟩
  have hh : 0<(limitsQ o).1 := by
    have ht : (0:ℝ)<(Cut.br (limitsQ o)).1 := by
      rw [limits_cast o h.base.model]
      exact (floor_pos a o.n).trans_le (le_max_left ..)
    simpa [Cut.br] using ht
  exact hh.le

theorem amount_cast (h : Basis o a) : (amount o:ℝ)=slopeAt o a o.t := by
  simp [amount,slopeAt,Hermite.numerator,coefficient_cast o h.model]

theorem compareRisk_sound (h : Basis o a) (he : LimitsOf o P l u) (ht : 0≤(o.t:ℝ))
    (hh : Admitted o P) (s : ℕ) (R : ℚ) :
    Says (risk o a o.t l u) R (compareRisk o P R s hh).outcome := by
  have hm := true_ends h he ht
  have hn : 0≤risk o a o.t l u := div_nonneg (sub_nonneg.mpr hm) (by norm_num)
  obtain ⟨hl,hv⟩ := factor h he ht
  have hc : risk o a o.t l u=((amount o:ℝ)/l-(amount o:ℝ)/u)/2 := by
    rw [amount_cast h]
    unfold risk valueAt slopeAt Hermite.heat
    ring
  rw [compareRisk]
  split
  · rename_i hR
    exact (show (R:ℝ)<0 by exact_mod_cast hR).trans_le hn
  rename_i hR
  have h₀ := not_lt.mp hR
  split
  · rename_i hd
    rw [hc]
    refine (says_gap (by exact_mod_cast hd : (0:ℝ)<amount o)
      (by exact_mod_cast h₀) hl (hl.trans_le he.ordered)).mp ?_
    have hy := gap_sound hh (div_nonneg (mul_nonneg (by norm_num : (0:ℚ)≤2) h₀) hd.le) he s
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] at hy
    exact hy
  rename_i hd
  have hy : (amount o:ℝ)=0 := le_antisymm (by exact_mod_cast not_lt.mp hd)
    (by rwa [amount_cast h])
  rw [hy,zero_div,zero_div,sub_self,zero_div] at hc
  rw [hc]
  split
  · rename_i hz
    exact (show (R:ℝ)=0 by exact_mod_cast hz).symm
  exact (show (0:ℝ)<R by exact_mod_cast lt_of_le_of_ne h₀ (Ne.symm ‹_›))

end Kasumi.Condition
#print axioms Kasumi.Condition.admitted
#print axioms Kasumi.Condition.amount_cast
#print axioms Kasumi.Condition.compareRisk_sound
