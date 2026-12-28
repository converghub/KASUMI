import HyperMath
import GridSample

/-! Pairing a sample with its complement eliminates the sign of the
sample fluctuation. Together with the exact variance this closes the
absolute-loss bound at half the number of sites in the slab. -/
noncomputable section
namespace Kasumi.Band
open Finset
variable {V : Type} [DecidableEq V]

theorem contrast {A P : Finset V} {k : ℕ} (hP : P ⊆ A) (hc : A.card = 2*k) :
    (2*(k:ℝ)-1) * (∑ S ∈ powersetCard k A,
      (2 * total S (signs P) - total A (signs P))^2) =
      ((powersetCard k A).card:ℝ) * ((2*(k:ℝ))^2 - (total A (signs P))^2) := by
  have hp := card_le_card hP
  rw [hc] at hp
  have he : (∑ S ∈ powersetCard k A, (2 * total S (signs P) - total A (signs P))^2) =
      ∑ S ∈ powersetCard k A, (4*((S ∩ P).card:ℝ) - 2*P.card)^2 := by
    refine sum_congr rfl fun S hs => ?_
    rw [signs_total,signs_total,inter_eq_right.mpr hP,hc,(mem_powersetCard.mp hs).2]
    push_cast
    ring
  rw [he,sum_ways hP k (fun j => (4*(j:ℝ) - 2*P.card)^2),card_powersetCard,
    signs_total,inter_eq_right.mpr hP,hc,Nat.cast_mul,Nat.cast_ofNat]
  exact half_moment hp

private theorem complement {A : Finset V} {k : ℕ} (hc : A.card = 2*k)
    (f : Finset V → ℝ) :
    (∑ S ∈ powersetCard k A, f (A \ S)) = ∑ S ∈ powersetCard k A, f S := by
  have member (S : Finset V) (hS : S ∈ powersetCard k A) :
      A \ S ∈ powersetCard k A := by
    obtain ⟨h,hc'⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff h,hc,hc']; omega⟩
  have back (S : Finset V) (hS : S ∈ powersetCard k A) : A \ (A \ S) = S := by
    have h := (mem_powersetCard.mp hS).1
    ext i
    simp only [mem_sdiff]
    exact ⟨fun hi => by_contra fun hn => hi.2 ⟨hi.1,hn⟩,fun hi => ⟨h hi,fun hn => hn.2 hi⟩⟩
  exact sum_bij' (fun S _ => A \ S) (fun S _ => A \ S) member member back back
    (fun _ _ => rfl)

private theorem pair_bound {F Y t : ℝ} (ht : 0 < t) (hf : |F| ≤ t) :
    3*t*(|F - 4/3*Y| + |F - 4/3*(F-Y)|) ≤ 2*(t^2 + (2*Y-F)^2) := by
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hf).2 ht.le
  have hn := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 ht.le
  rcases le_total 0 (F - 4/3*Y) with h|h <;>
    rcases le_total 0 (F - 4/3*(F-Y)) with g|g <;>
      first | rw [abs_of_nonneg h,abs_of_nonneg g] | rw [abs_of_nonneg h,abs_of_nonpos g]
            | rw [abs_of_nonpos h,abs_of_nonneg g] | rw [abs_of_nonpos h,abs_of_nonpos g]
  all_goals linarith only [hp,hn,sq_nonneg (2*Y-F),sq_nonneg (t+(2*Y-F)),sq_nonneg (t-(2*Y-F))]

private theorem tune {m F : ℝ} (hm : 3 ≤ m) (hF : |F| ≤ 2*m) :
    ∃ t : ℝ, 0 < t ∧ |F| ≤ t ∧
      (2*(m*m))^2 - F^2 ≤ (2*(m*m)-1) * (3*m*t-t^2) := by
  have hm2 : 9 ≤ m*m := by nlinarith
  have h0 : 0 < m := by linarith only [hm]
  rcases le_total |F| (3*m/2) with h|h
  · refine ⟨3*m/2,by positivity,h,?_⟩
    linarith only [mul_nonneg (show 0 ≤ 2*m*m - 9 by linarith only [hm2])
      (sq_nonneg m),sq_nonneg F]
  · have hf2 := (sq_le_sq₀ (by positivity) (abs_nonneg F)).mpr h
    rw [sq_abs] at hf2
    refine ⟨|F|,by linarith only [h,h0],le_rfl,?_⟩
    have hd := mul_nonneg (show 0 ≤ 2*m*m-1 by linarith only [hm2])
      (mul_nonneg (show 0 ≤ |F|-m by linarith only [h,hm]) (sub_nonneg.mpr hF))
    linarith only [hd,hf2,hm2]

theorem half_bound {A P : Finset V} {m : ℕ} (hP : P ⊆ A) (hm : 3 ≤ m)
    (hc : A.card = 2*(m*m)) (hf : |total A (signs P)| ≤ 2*(m:ℝ)) :
    (∑ S ∈ powersetCard (m*m) A, |total A (signs P) - 4/3*total S (signs P)|) ≤
      (A.card.choose (m*m):ℝ) * m := by
  let W := powersetCard (m*m) A
  let F := total A (signs P)
  let X (S : Finset V) := 2*total S (signs P)-F
  let L (S : Finset V) := |F - 4/3*total S (signs P)|
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨t,ht,hft,hu⟩ := tune hm' hf
  have hc' := contrast hP hc
  rw [Nat.cast_mul] at hc'
  have he : (∑ S ∈ W, X S ^ 2) ≤ W.card * (3*m*t-t^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*((m:ℝ)*m)-1 by nlinarith)
    have h := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) W.card)
    unfold X F
    rw [hc']
    exact h.trans_eq (by ring)
  have hsum : (∑ S ∈ W, 3*t*(L S + L (A \ S))) ≤ ∑ S ∈ W, 2*(t^2 + X S^2) := by
    refine sum_le_sum fun S hS => ?_
    have hs := sum_sdiff_eq_sub (f := signs P) (mem_powersetCard.mp hS).1
    change total (A \ S) (signs P) = F - total S (signs P) at hs
    unfold L
    rw [hs]
    exact pair_bound ht hft
  rw [← mul_sum,← mul_sum,sum_add_distrib,complement hc L,sum_add_distrib,
    sum_const,nsmul_eq_mul] at hsum
  rw [← card_powersetCard]
  change (∑ S ∈ W, L S) ≤ W.card * (m:ℝ)
  apply le_of_mul_le_mul_left _ ht
  linarith only [hsum,he]

end Kasumi.Band

namespace Kasumi.Grid
open Band
theorem half_sample {m : ℕ} (hm : 3 ≤ m) :
    LinearCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) (m*m) m := by
  let A := slab (2*m) (2*m) m
  have hc : A.card = 2*(m*m) := by
    unfold A; rw [slab_card (by omega),mul_assoc]
  have hcut : cut (unitGrid (2*m) (2*m)) A = 2*(m:ℝ) := by
    unfold A
    rw [unitGrid,slab_cut zero_le_one zero_le_one (by omega) (by omega),mul_one]
    push_cast
    rfl
  refine uniform_subset (a := 4/3) (show m*m ≤ A.card by omega) ?_
  rintro _ ⟨⟨f,hf,rfl⟩,hr⟩
  have ht := cut_bound hf A
  rw [hcut] at ht
  obtain ⟨P,hP,hl,hu,he⟩ := signed_worst A (Finset.powersetCard (m*m) A) _ (4/3)
    (m*m+m) (by omega) (fun _ hs => (Finset.mem_powersetCard.mp hs).1)
    (fun i _ => hr i) (ht.trans (by rw [hc]; push_cast; exact le_of_eq (by ring)))
  refine he.trans (half_bound hP hm hc ?_)
  rw [signs_total, Finset.inter_eq_right.mpr hP,abs_of_nonneg (by
    apply sub_nonneg.mpr; exact_mod_cast hl)]
  rw [hc]
  have hh : (P.card : ℝ) ≤ m*m+(m:ℝ) := by exact_mod_cast hu
  push_cast
  linarith only [hh]

end Kasumi.Grid
#print axioms Kasumi.Band.contrast
#print axioms Kasumi.Grid.half_sample
