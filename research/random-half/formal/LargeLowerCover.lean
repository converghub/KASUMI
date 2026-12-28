import LargeLowerPulse
import LargeLowerChecks

/-! A positive five-pulse majorant for the one-sided exponential tail. Every subinterval is certified by a rational inequality. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {i c : ℕ} {y : ℝ}

def cover (y : ℝ) := (64 + 10072*pulse (y-(10:ℕ)/100) + 2236*pulse (y-(126:ℕ)/100) +
  723*pulse (y-(227:ℕ)/100) + 244*pulse (y-(322:ℕ)/100) +
  71*pulse (y-(414:ℕ)/100))/10000

theorem cover_base (y : ℝ) : 64/10000 ≤ cover y := by
  unfold cover
  linarith only [pulse_pos (y-(10:ℕ)/100),pulse_pos (y-(126:ℕ)/100),
    pulse_pos (y-(227:ℕ)/100),pulse_pos (y-(322:ℕ)/100),pulse_pos (y-(414:ℕ)/100)]

theorem cover_pos (y : ℝ) : 0 ≤ cover y := le_trans (by norm_num) (cover_base y)

def width (i c : ℕ) := max (Cert.delta i c) (Cert.delta (i+1) c)
def power (i c : ℕ) := (80000-width i c^2)^16

def score (i : ℕ) := 64*80000^16 + 10072*power i 10 + 2236*power i 126 +
  723*power i 227 + 244*power i 322 + 71*power i 414

def localCheck (i : ℕ) :=
  decide (10000*80000^16*10000^100 ≤ score i*(10000+i)^100)

set_option maxRecDepth 10000 in
theorem certificate : Cert.every localCheck 600 = true := by decide +kernel

theorem step_exp (h : (i:ℝ) ≤ 100*y) :
    ((10000+(i:ℝ))/10000)^100 ≤ exp y := by
  have hx : (10000+(i:ℝ))/10000 ≤ y/100+1 := by linarith only [h]
  have ht := pow_le_pow_left₀ (by positivity) (hx.trans (add_one_le_exp _)) 100
  rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0)] at ht
  exact ht

theorem width_bound (lo : (i:ℝ) ≤ 100*y) (hi : 100*y ≤ i+1) (c : ℕ) :
    |(y-(c:ℝ)/100)/2| ≤ (width i c:ℝ)/200 := by
  have hl : |(i:ℝ)-c| ≤ width i c := by
    rw [← Cert.delta_cast]
    exact Nat.cast_le.mpr (le_max_left ..)
  have hu : |(i:ℝ)+1-c| ≤ width i c := by
    rw [← Nat.cast_add_one,← Cert.delta_cast]
    exact Nat.cast_le.mpr (le_max_right ..)
  rw [abs_le] at hl hu ⊢
  constructor <;> linarith only [lo,hi,hl.1,hu.2]

theorem pulse_floor (lo : (i:ℝ) ≤ 100*y) (hi : 100*y ≤ i+1) (c : ℕ) :
    (power i c:ℝ)/80000^16 ≤ pulse (y-c/100) := by
  by_cases h : width i c^2 ≤ 80000
  · have hs : (width i c:ℝ)^2 ≤ 80000 := by exact_mod_cast h
    have hb := width_bound lo hi c
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hw : |(y-(c:ℝ)/100)/2| ≤ 2 := by nlinarith only [hh,hs]
    have hu := cos_local (abs_nonneg _) hw
    rw [cos_abs] at hu
    rw [power,Nat.cast_pow,Nat.cast_sub h,Nat.cast_pow,Nat.cast_ofNat,← div_pow,pulse]
    exact pow_le_pow_left₀ (by linarith only [hs]) (by linarith only [hh,hu]) _
  rw [power,Nat.sub_eq_zero_of_le (le_of_not_ge h),zero_pow (by decide : 16 ≠ 0),
    Nat.cast_zero,zero_div]
  exact pulse_pos _

theorem score_le (lo : (i:ℝ) ≤ 100*y) (hi : 100*y ≤ i+1) :
    (score i:ℝ)/(10000*80000^16) ≤ cover y := by
  unfold score cover
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [pulse_floor lo hi 10,pulse_floor lo hi 126,pulse_floor lo hi 227,
    pulse_floor lo hi 322,pulse_floor lo hi 414]

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.score_le
#print axioms Kasumi.Grid.Large.Phase.certificate
