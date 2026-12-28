import DeepFloorWeights

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
open OrderLaw.Oracle (Reads)
variable {I V : Type} [DecidableEq I] {p q k m : ℕ} {u : ℝ}


/-- The square of the endpoint variation on a fixed-size population.
The prefactor 1/3 holds for N at least four. -/
theorem second (U : Finset I) (f : I → ℝ) (hz : ∑ i ∈ U, f i = 0) (hn : 4 ≤ U.card)
    (p : ℕ) :
    mass U p (fun S => (∑ i ∈ S, f i)^2) ≤
      ((U.card.choose p):ℝ) * ((∑ i ∈ U, (f i)^2)/3) := by
  cases p with
  | zero => simp only [mass,powersetCard_zero,sum_singleton,sum_empty,ne_eq,
        OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]; positivity
  | succ p =>
  let z := ((U.card-1).choose p : ℝ)
  have ht : (4:ℝ) ≤ U.card := by exact_mod_cast hn
  have hy : 0 < (U.card:ℝ)-1 := by linarith only [ht]
  have hw (i : I) (hi : i ∈ U) :
      mass U (p+1) (fun S => (if i ∈ S then (1:ℝ) else 0) * (∑ j ∈ S, f j)) =
        z*(1-p/((U.card:ℝ)-1))*f i := by
    have h0 : mass (U.erase i) (p+1)
        (fun S => (if i ∈ S then (1:ℝ) else 0)*(∑ j ∈ S, f j)) = 0 := by
      refine sum_eq_zero fun S hS => ?_
      have h : i ∉ S := fun hs => (mem_erase.mp ((mem_powersetCard.mp hS).1 hs)).1 rfl
      simp [h]
    have he := mass_insert (U.erase i) (by simp : i ∉ U.erase i) p
      (fun S => (if i ∈ S then (1:ℝ) else 0) * (∑ j ∈ S, f j))
    rw [insert_erase hi,h0,zero_add] at he
    rw [he]
    have hs : ∑ j ∈ U.erase i, f j = (-f i / ((U.card:ℝ)-1)) * (U.erase i).card := by
      rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one,
        div_mul_cancel₀ _ hy.ne',sum_erase_eq_sub hi,hz,zero_sub]
    have h' : mass (U.erase i) p (fun S => (if i ∈ insert i S then (1:ℝ) else 0) *
        (∑ j ∈ insert i S, f j)) =
        mass (U.erase i) p (fun S => f i + ∑ j ∈ S, f j) := by
      refine sum_congr rfl fun S hS => ?_
      have h : i ∉ S := fun hs => (mem_erase.mp ((mem_powersetCard.mp hS).1 hs)).1 rfl
      simp [sum_insert h]
    rw [h']
    have hv := average (U.erase i) p f _ hs
    unfold mass at hv ⊢
    rw [sum_add_distrib,hv,sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem hi]
    unfold z
    ring
  have he (S : Finset I) (hS : S ∈ powersetCard (p+1) U) :
      (∑ i ∈ S, f i)^2 =
        ∑ i ∈ U, f i*((if i ∈ S then (1:ℝ) else 0) * (∑ j ∈ S, f j)) := by
    simp only [← mul_assoc,← sum_mul,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powersetCard.mp hS).1,sq]
  have hp : z * U.card = (U.card.choose (p+1):ℝ) * (p+1:ℕ) := by
    have ha := average U (p+1) (fun _ => 1) 1 (by simp)
    rw [random_sum] at ha
    simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using ha
  have hr : z*(1-p/((U.card:ℝ)-1)) ≤ (U.card.choose (p+1):ℝ)/3 := by
    have h1 : 0 < (U.card:ℝ) := by linarith only [ht]
    apply le_of_mul_le_mul_right _ h1
    rw [mul_right_comm _ _ (U.card:ℝ),hp]
    apply le_of_mul_le_mul_right _ hy
    have hf : ((p+1:ℕ):ℝ)*(1-p/((U.card:ℝ)-1))*((U.card:ℝ)-1) ≤
        U.card*((U.card:ℝ)-1)/3 := by
      push_cast
      rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hy.ne']
      linarith only [sq_nonneg (2*((p:ℝ)+1)-U.card),
        mul_nonneg h1.le (sub_nonneg.mpr ht)]
    linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (U.card.choose (p+1)))]
  unfold mass at *
  rw [sum_congr rfl he,sum_comm]
  have hl (i : I) (hi : i ∈ U) : (∑ S ∈ powersetCard (p+1) U, f i *
      ((if i ∈ S then (1:ℝ) else 0) * (∑ j ∈ S, f j))) =
        z*(1-p/((U.card:ℝ)-1))*(f i)^2 := by
    rw [← mul_sum,hw i hi]
    ring
  rw [sum_congr rfl hl,← mul_sum]
  refine (mul_le_mul_of_nonneg_right hr (sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq ?_
  ring

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.second
