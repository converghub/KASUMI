import PacketJoint
import PressureExactTotal

/-! The compact equality witness is recognized using dyadic refinement and Euclidean division. The denominator never needs to be supplied. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))
variable {z₀ r₀ : ℚ} {o : Ordering}

def smallCandidate (N : ℕ) (b d : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  let X := steps N b d P k
  PressureExact.recover k X.1 X.2

include hn hb hd h
theorem recognize (hz : (z₀:ℝ)=limitZ a N (liftAll P))
    (hk : (z₀.num.toNat+z₀.den)^2<2^k) :
    smallCandidate N b d P k=z₀ := by
  obtain ⟨hl,_,hu⟩ := bracket hn hb hd h k
  have hf : shrink N b d≤1 := by
    have hh := (range N (floor_pos a) (width_nonneg a)).2.le
    rw [←hb,←hd,←cast_shrink] at hh
    exact_mod_cast hh
  have hs := positions hn hb hd h k
  have hm := hs.near.trans_eq hz.symm
  have ht := hz.trans_le hs.far
  have he := PressureExact.ratio_of_nonneg ((show (0:ℝ)≤(z₀:ℝ) from
    (show (0:ℝ)≤((steps N b d P k).1:ℝ) by exact_mod_cast hl).trans hm))
  have hh : ((z₀.num.toNat:ℚ)/z₀.den:ℚ)=z₀ := by
    apply Rat.cast_injective (α:=ℝ);push_cast;exact he.symm
  rw [smallCandidate]
  refine Eq.trans (PressureExact.recover_exact hl (hu.trans hf) z₀.den_pos
    ?_ ?_ hk (hs.size.trans (div_le_div_of_nonneg_right hf (by positivity)))) hh
  · rw [hh];exact_mod_cast hm
  rw [hh];exact_mod_cast ht

theorem low_denominator (hz : (z₀:ℝ)=limitZ a N (liftAll P))
    (hk : 4*z₀.den^2<2^k) :
    smallCandidate N b d P k=z₀ := by
  apply recognize hn hb hd h hz
  obtain ⟨hl,hu⟩ := limit_bounds hn h a
  rw [←hz] at hl hu
  have hh := hu.trans (range N (floor_pos a) (width_nonneg a)).2.le
  rw [PressureExact.ratio_of_nonneg hl,div_le_iff₀ (by exact_mod_cast z₀.den_pos :
    (0:ℝ)<z₀.den),one_mul] at hh
  have he : z₀.num.toNat≤z₀.den := by exact_mod_cast hh
  nlinarith [Nat.pow_le_pow_left (Nat.add_le_add_right he z₀.den) 2]

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.recognize
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.low_denominator
