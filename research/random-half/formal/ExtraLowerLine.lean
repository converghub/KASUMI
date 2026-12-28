import ExtraLowerTrack

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]


namespace Line

def primitive (f : ℤ → ℝ) (z : ℤ) :=
  (∑ i ∈ range z.toNat, f i) - ∑ i ∈ range (-z).toNat, f (-(i:ℤ)-1)

theorem step (f : ℤ → ℝ) (z : ℤ) :
    primitive f (z+1) - primitive f z = f z := by
  unfold primitive
  by_cases hz : 0 ≤ z
  · rw [show (z+1).toNat = z.toNat+1 by omega,
      show (-(z+1)).toNat = (-z).toNat by omega,sum_range_succ,
      Int.toNat_of_nonneg hz]
    ring
  rw [show (-z).toNat = (-(z+1)).toNat+1 by omega,
    show (z+1).toNat = z.toNat by omega,sum_range_succ,
    show -((-(z+1)).toNat:ℤ)-1 = z by omega]
  ring

theorem forward {f : ℤ → ℝ} {D : ℝ} (h : ∀ z, |f (z+1)-f z| ≤ D)
    {a b : ℤ} (ha : f a = 0) (hb : a ≤ b) : |f b| ≤ (b-a:ℤ)*D := by
  let u (i : ℕ) := f (a+i)
  have ht := abs_sum_le_sum_abs (fun i => u (i+1)-u i) (range (b-a).toNat)
  have hu (i : ℕ) : |u (i+1)-u i| ≤ D := by
    simpa [u,add_assoc] using h (a+i)
  have hv := ht.trans (sum_le_sum (fun i _ => hu i))
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at hv
  have he : u (b-a).toNat = f b := by unfold u; congr 1; omega
  have hz : u 0 = 0 := by simp [u,ha]
  rw [he,hz,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hb)] at hv
  exact hv

theorem backward {f : ℤ → ℝ} {D : ℝ} (h : ∀ z, |f (z+1)-f z| ≤ D)
    {a b : ℤ} (hb : f b = 0) (ha : a ≤ b) : |f a| ≤ (b-a:ℤ)*D := by
  have h' (z : ℤ) : |f (-(z+1))-f (-z)| ≤ D := by
    rw [abs_sub_comm,← show -(z+1)+1 = -z by omega]
    exact h _
  have ht := forward (f:=fun x => f (-x)) h' (a:=-b) (b:=-a) (by simpa only [neg_neg] using hb) (by omega)
  simpa only [neg_neg,neg_sub_neg] using ht

end Line

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Line.step
#print axioms Kasumi.Grid.Extra.Line.forward
#print axioms Kasumi.Grid.Extra.Line.backward
