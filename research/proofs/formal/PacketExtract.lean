import PacketTests

/-! At a rational tie, the active channel recovers the rational pressure witness by the last two rows of the displacement iteration. -/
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

def candidate (n : ℕ) (b r : ℚ) (C : Channel ℚ) : ℚ :=
  let N := n+2
  let p := (cache (companion (n+2) b r)).get
  shrink N b (Ray.number p (gain N C.degree C.shift) C.degree (2*C.error))

theorem positive_row (hx : 0<x) (hb : 0<(b:ℝ))
    (hr : (r₀:ℝ)=heatGap (n+2) (b:ℝ) x) :
    ∀ i, 0<companion (n+2) b r₀ i := by
  intro i
  have hp : 0<normGap (n+2) b r₀ := by
    have hh := norm_pos (show 0<n+2 by omega) hb hx
    rw [←hr,←rational_norm] at hh
    exact_mod_cast hh
  have hb' : 0<b := by exact_mod_cast hb
  have he := Transfer.positive i.isLt
  unfold companion value;positivity

theorem realization (C : Channel ℚ)
    (hx : 0<x) (hb : 0<(b:ℝ)) (hr : (r₀:ℝ)=heatGap (n+2) (b:ℝ) x)
    (hc : 0≤(C.shift:ℝ)) (hk : n+2≤C.degree)
    (he : sense (n+2) C.degree (C.shift:ℝ) x=2*(C.error:ℝ)) :
    (candidate n b r₀ C:ℝ)=shrink (n+2) (b:ℝ) x := by
  have hp := root_correct (n:=n+1) hb hx hr
  have hn (j : ℕ) : 0≤gain (n+2) C.degree C.shift j := by
    have hg := gain_nonneg (n+2) C.degree j hc
    rw [←rational_gain] at hg
    exact_mod_cast hg
  have ht : 0<gain (n+2) C.degree C.shift C.degree := by
    have hs : (0:ℝ)<gain (n+2) C.degree (C.shift:ℝ) C.degree := by
      rw [top];exact Nat.cast_pos.mpr (positive_coefficient (by omega) hk)
    rw [←rational_gain] at hs
    exact_mod_cast hs
  rw [candidate,cache_eq,cast_shrink]
  congr 1
  exact Ray.recover_root hp (positive_row hx hb hr) hn hk ht (by
    simpa only [rational_gain,Rat.cast_mul,Rat.cast_ofNat,sense] using he)

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.positive_row
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.realization
