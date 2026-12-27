import BuriedResolution

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {N : ℕ} {S T : Train a}

open Extremal
variable {v : Range} {ε s : ℝ}

def effective (a : Range) (s : ℝ) (N : ℕ) (ε : ℝ) (hs : 0 ≤ s) (he : 0 ≤ ε) : Range :=
  let w := (ε/(4*N*lag a s))^((N:ℝ)⁻¹)
  let h : 0 ≤ w :=
    Real.rpow_nonneg (div_nonneg he (mul_nonneg (by positivity) (lag_pos a hs).le)) _
  ⟨a.lo,min a.hi (a.lo+4*w),a.strong,le_min a.valid (by linarith)⟩

theorem resolves (a : Range) (hs : 0 ≤ s) (he : 0 ≤ ε) (hn : 0 < N) :
    Resolution a s N ε (effective a s N ε hs he) := by
  let w := (ε/(4*N*lag a s))^((N:ℝ)⁻¹)
  let b := effective a s N ε hs he
  have hb : b.hi = min a.hi (a.lo+4*w) := rfl
  have hl : b.lo = a.lo := rfl
  have hp := lag_pos a hs
  have hd : 0 < 4*(N:ℝ)*lag a s := by positivity
  have hw : lag a s * (4*N*w^N) = ε := by
    unfold w
    rw [rpow_inv_natCast_pow (div_nonneg he hd.le) hn.ne']
    field_simp
    ring
  have hv : span b/2 ≤ w := by
    unfold span
    linarith only [hl,hb,min_le_right a.hi (a.lo+4*w)]
  refine ⟨hl,min_le_left _ _,?_,?_⟩
  · change lag a s*(4*N*(span b/2)^N) ≤ ε
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold span; linarith only [b.valid]) hv _) (by positivity)) hp.le).trans_eq hw
  rcases le_total a.hi (a.lo+4*w) with h|h
  · exact .inr (hb.trans (min_eq_left h))
  left
  have hh : span b/2 = w := by
    unfold span
    rw [hb,min_eq_right h,hl]
    ring
  change ε ≤ lag a s*(4*N*(span b/2)^N)
  rw [hh,hw]

end Kasumi.Buried
#print axioms Kasumi.Buried.resolves
