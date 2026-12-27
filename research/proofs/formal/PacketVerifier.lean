import PacketTests

/-! A one-number certificate checked without a spectral test, reference pressures or root isolation. -/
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

def verify (N : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (z : ℚ) : Option Ordering :=
  if w=0 then some (Ray.cmp 0 r)
  else if 0≤z ∧ z≤shrink N b d then
    let L := level N b w z
    if L<r then if strictTest N b d z P then none else some .lt
    else if r<L then if weakTest N b z P then some .gt else none
    else if weakTest N b z P ∧ ¬strictTest N b d z P then some .eq else none
  else none

include hb hd
theorem in_box (hz : 0≤z₀ ∧ z₀≤shrink N b d) :
    (z₀:ℝ)∈Set.Icc (0:ℝ) (shrink N (base a) (depthOf a)) := by
  rw [←hb,←hd,←cast_shrink]
  exact ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩

include hn h
theorem relative (hw : 0≤w) (hz : 0≤z₀ ∧ z₀≤shrink N b d) :
    ((level (R:=ℚ) N b w z₀:ℝ)≤radius a N (liftAll P) w ∨
      ¬weakTest N b z₀ P=true) ∧
    (radius a N (liftAll P) w≤(level (R:=ℚ) N b w z₀:ℝ) ∨
      strictTest N b d z₀ P=true) := by
  have ho := ordered hn (show 0≤(w:ℝ) by exact_mod_cast hw) a
  have ht := limit_bounds hn h a
  have hv := in_box hb hd hz
  rw [cast_level,hb,←optimal hn h,weak_correct hn hb hd h hz.1 hz.2,
    strict_correct hn hb hd h hz.1 hz.2]
  exact ⟨or_iff_not_imp_right.mpr (fun h₁ => ho hv ht (not_not.mp h₁)),
    or_iff_not_imp_right.mpr (fun h₁ => ho ht hv (not_lt.mp h₁))⟩

theorem sound (hw : 0≤w) (he : verify N b d w r₀ P z₀=some o) :
    Ray.Rel o (radius a N (liftAll P) w) (r₀:ℝ) := by
  rw [verify] at he
  split at he
  · rename_i ht
    rw [←Option.some.inj he,scaled,ht,Rat.cast_zero,mul_zero,zero_mul]
    simpa only [Rat.cast_zero] using Ray.compare_real 0 r₀
  split at he
  · rename_i hz
    dsimp only at he
    have hp := relative hn hb hd h hw hz
    split at he
    · rename_i hl
      split at he
      · contradiction
      rw [←Option.some.inj he,Ray.less]
      exact (hp.2.resolve_right ‹_›).trans_lt (by exact_mod_cast hl)
    rename_i hl
    split at he
    · rename_i hr
      split at he
      · rw [←Option.some.inj he,Ray.greater]
        exact lt_of_lt_of_le (by exact_mod_cast hr) (hp.1.resolve_right (not_not.mpr ‹_›))
      contradiction
    rename_i hr
    split at he
    · rename_i hv
      rw [←Option.some.inj he,Ray.equal]
      exact (le_antisymm (hp.2.resolve_right hv.2)
        (hp.1.resolve_right (not_not.mpr hv.1))).trans
        (by exact_mod_cast le_antisymm (not_lt.mp hr) (not_lt.mp hl))
    contradiction
  contradiction

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.in_box
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.relative
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.sound
