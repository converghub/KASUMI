import ImpactDesignWeights

/-! The separate drag and shear errors can be large. Their sum satisfies a smaller bound by using opposite one-step inequalities. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

variable {D F S : ℝ}

theorem gap_pos (H : Stable b c z u v) : 0 < b+c :=
  lt_of_lt_of_le (by norm_num) H.spread

theorem price_pos (H : Stable b c z u v) : 0 < u-v := by
  have hh : 1 + 14*v ≤ 16*u :=
    le_trans (le_add_of_nonneg_right (div_nonneg (by positivity) (gap_pos H).le)) H.limit
  linarith only [H.scale,hh,H.liquid]

theorem one_step (H : Stable b c z u v)
    (hp : |b*D-S/14| ≤ r) (hn : |-c*D-S/14| ≤ r) :
    |D| ≤ 2*r/(b+c) ∧ |S| ≤ 14*r := by
  rw [abs_le] at hp hn
  constructor
  · rw [abs_le,←neg_div,le_div_iff₀ (gap_pos H),div_le_iff₀ (gap_pos H)]
    constructor <;> linarith only [hp.1,hp.2,hn.1,hn.2]
  rw [abs_le]
  rcases le_total D 0 with h|h
  · constructor <;> linarith only [hp.1,hn.2,mul_nonpos_of_nonneg_of_nonpos H.pos h,
      mul_nonpos_of_nonneg_of_nonpos H.neg h]
  constructor <;> linarith only [hp.2,hn.1,mul_nonneg H.pos h,mul_nonneg H.neg h]

theorem liquid_price (H : Stable b c z u v) (hr : 0 ≤ r)
    (hd : |D| ≤ 2*r/(b+c)) (hs : |S| ≤ 14*r) (hf : |z*D-u*F-v*S| ≤ r) :
    |F| ≤ 16*r := by
  have hh : |z*D| ≤ (2*|z|/(b+c))*r := by
    rw [abs_mul,show 2*|z|/(b+c)*r = |z| * (2*r/(b+c)) by ring]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hv : |v*S| ≤ v*(14*r) := by
    rw [abs_mul,abs_of_nonneg H.solid]
    exact mul_le_mul_of_nonneg_left hs H.solid
  rw [abs_le] at hh hv hf ⊢
  constructor
  · apply (mul_le_mul_iff_of_pos_left H.liquid).mp
    linarith only [hh.1,hv.2,hf.2,mul_le_mul_of_nonneg_right H.limit hr]
  apply (mul_le_mul_iff_of_pos_left H.liquid).mp
  linarith only [hh.2,hv.1,hf.1,mul_le_mul_of_nonneg_right H.limit hr]

theorem combined_price (H : Stable b c z u v)
    (hp : |b*D-S/14| ≤ r) (hn : |-c*D-S/14| ≤ r)
    (hf : |z*D-u*F-v*S| ≤ r) : |D+F+S| ≤ 16*r := by
  have hu := (price_pos H).le
  rw [abs_le] at hp hn hf ⊢
  have he : (2*u+14*v)*r = 1*r := congrArg (· * r) H.scale
  constructor <;> apply (mul_le_mul_iff_of_pos_left H.liquid).mp
  · rcases le_total D 0 with h|h
    · linarith only [he,hf.2,mul_le_mul_of_nonneg_left hn.2 hu,
        mul_le_mul_of_nonpos_right H.right h]
    linarith only [he,hf.2,mul_le_mul_of_nonneg_left hp.2 hu,
      mul_le_mul_of_nonneg_right H.left h]
  rcases le_total D 0 with h|h
  · linarith only [he,hf.1,mul_le_mul_of_nonneg_left hp.1 hu,
      mul_le_mul_of_nonpos_right H.left h]
  linarith only [he,hf.1,mul_le_mul_of_nonneg_left hn.1 hu,
    mul_le_mul_of_nonneg_right H.right h]

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.gap_pos
#print axioms Kasumi.Impact.Port.Design.price_pos
#print axioms Kasumi.Impact.Port.Design.one_step
#print axioms Kasumi.Impact.Port.Design.liquid_price
#print axioms Kasumi.Impact.Port.Design.combined_price
