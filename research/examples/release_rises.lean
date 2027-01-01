import release_order
import release_bounds

/-! Varying the intermediate state changes the transmitted water wave.
A finite difference of each velocity jump can be expressed in terms of
three secant speeds, so the comparison is strict for arbitrarily close
intermediate stretches without a derivative bound on any square root. -/
noncomputable section
namespace Kasumi.Release
open Set

theorem secant_gap {u v q a b c : ℝ}
    (h : (q-u)*a^2 - (q-v)*b^2 = (v-u)*c^2) :
    ((q-u)*a-(q-v)*b)*(a+b) = (v-u)*(c^2+a*b) := by
  linear_combination h

theorem split_rises {z : ℝ} (hz : z ∈ Icc 0.978 0.982) :
    StrictMonoOn (fun y => mismatch y z) (Icc 0.6 0.601) := by
  intro u hu v hv huv
  have hx : 0.6 ≤ x := by norm_num [x]
  have hz' : 0.6 ≤ z := by linarith only [hz.1]
  have h₁ : ((x-u)*S x u-(x-v)*S x v)*(S x u+S x v) =
      (v-u)*((S u v)^2+S x u*S x v) := by
    apply secant_gap
    linear_combination S_sq hx hv.1 / 2 - S_sq hx hu.1 / 2 - S_sq hu.1 hv.1 / 2
  have h₂ : ((z-u)*S u z-(z-v)*S v z)*(S u z+S v z) =
      (v-u)*((S u v)^2+S u z*S v z) := by
    apply secant_gap
    linear_combination S_sq hu.1 hz' / 2 - S_sq hv.1 hz' / 2 - S_sq hu.1 hv.1 / 2
  have hc : S u v ∈ Icc 2.1 2.3 := by
    apply enclose_speed hu hv <;> norm_num [crossedSquare]
  obtain ⟨hau,hbu⟩ := split_speed hu hz
  obtain ⟨hav,hbv⟩ := split_speed hv hz
  have factors {a b : ℝ} (ha : a ∈ Icc 2.06 2.09) (hb : b ∈ Icc 2.01 2.04) :
      0 < a-b ∧ 0 < (S u v)^2-a*b := by
    have hp := mul_le_mul ha.2 hb.2 (by linarith only [hb.1]) (by norm_num)
    constructor
    · linarith only [ha.1,hb.2]
    · nlinarith only [hp,hc.1,sq_nonneg (S u v-2.1)]
  obtain ⟨hgu,hku⟩ := factors hau hbu
  obtain ⟨hgv,hkv⟩ := factors hav hbv
  have h : 0 < (mismatch v z-mismatch u z)*((S x u+S x v)*(S u z+S v z)) := by
    calc
      _ < (v-u)*((S x u-S u z)*((S u v)^2-S x v*S v z) +
          (S x v-S v z)*((S u v)^2-S x u*S u z)) :=
        mul_pos (sub_pos.mpr huv) (add_pos (mul_pos hgu hkv) (mul_pos hgv hku))
      _ = _ := by
        unfold mismatch
        linear_combination (S u z+S v z) * h₁ - (S x u+S x v) * h₂
  exact sub_pos.mp (pos_of_mul_pos_left h (mul_nonneg
    (by linarith only [hau.1,hav.1]) (by linarith only [hbu.1,hbv.1])))

end Kasumi.Release
end
#print axioms Kasumi.Release.secant_gap
#print axioms Kasumi.Release.split_rises
