import PacketVerifier

/-! Either separated endpoint certifies the decision. At a contact, one rational coordinate proves all three comparisons. -/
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

def passes (N : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (z : ℚ) :=
  (verify N b d w r P z).isSome

include hn hb hd h

theorem centered (he : (z₀:ℝ)=limitZ a N (liftAll P)) (w r : ℚ) :
    passes N b d w r P z₀=true := by
  have hl := limit_bounds hn h a
  rw [←he,←hd,←hb,←cast_shrink] at hl
  have hz : 0≤z₀ ∧ z₀≤shrink N b d :=
    ⟨by exact_mod_cast hl.1,by exact_mod_cast hl.2⟩
  have h₁ := (weak_correct hn hb hd h hz.1 hz.2).mpr he.le
  have h₂ := (strict_correct hn hb hd h hz.1 hz.2).not.mpr (not_lt.mpr he.ge)
  unfold passes
  rw [verify]
  split
  · rfl
  simp only [h₁,h₂,not_false_eq_true,and_self,if_true]
  split <;> first | rfl | split <;> rfl

theorem bracket (k : ℕ) :
    0≤(steps N b d P k).1 ∧ (steps N b d P k).1≤(steps N b d P k).2 ∧
    (steps N b d P k).2≤shrink N b d := by
  have he := positions hn hb hd h k
  exact ⟨he.low,by exact_mod_cast he.near.trans he.far,he.high⟩

theorem right_pass (hu : (band N b d w P k).2<r₀) :
    passes N b d w r₀ P (steps N b d P k).2=true := by
  obtain ⟨hx,hy,ht⟩ := bracket hn hb hd h k
  have hh := (strict_correct hn hb hd h (hx.trans hy) ht).not.mpr
    (not_lt.mpr (positions hn hb hd h k).far)
  rw [passes,verify]
  split
  · rfl
  rw [if_pos (And.intro (hx.trans hy) ht)]
  dsimp only
  rw [if_pos (show level N b w (steps N b d P k).2<r₀ from hu)]
  rfl

theorem left_pass (hu : r₀<(band N b d w P k).1) :
    passes N b d w r₀ P (steps N b d P k).1=true := by
  obtain ⟨hx,hy,ht⟩ := bracket hn hb hd h k
  have hh := (weak_correct hn hb hd h hx (hy.trans ht)).mpr (positions hn hb hd h k).near
  rw [passes,verify]
  split
  · rfl
  rw [if_pos (And.intro hx (hy.trans ht))]
  dsimp only
  have he : r₀<level N b w (steps N b d P k).1 := hu
  rw [if_neg (not_lt.mpr he.le),if_pos he]
  rfl

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.centered
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.bracket
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.right_pass
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.left_pass
