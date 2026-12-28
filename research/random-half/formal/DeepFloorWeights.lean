import ExtraLowerCases

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
open OrderLaw.Oracle (Reads)
variable {I V : Type} [DecidableEq I] {p q k m : ℕ} {u : ℝ}


theorem hit (U : Finset I) (p : ℕ) {i : I} (hi : i ∈ U) :
    mass U (p+1) (fun S => if i ∈ S then (1:ℝ) else 0) = (U.card-1).choose p := by
  have he := mass_insert (U.erase i) (by simp : i ∉ U.erase i) p
    (fun S => if i ∈ S then (1:ℝ) else 0)
  rw [insert_erase hi] at he
  rw [he]
  have h : mass (U.erase i) (p+1) (fun S => if i ∈ S then (1:ℝ) else 0) = 0 :=
    sum_eq_zero fun S hS => if_neg (fun hs => (mem_erase.mp ((mem_powersetCard.mp hS).1 hs)).1 rfl)
  rw [h,zero_add]
  simp [mass,card_erase_of_mem hi]

theorem random_sum (U : Finset I) (p : ℕ) (f : I → ℝ) :
    mass U (p+1) (fun S => ∑ i ∈ S, f i) =
      ((U.card-1).choose p:ℝ) * (∑ i ∈ U, f i) := by
  have hr (S : Finset I) (hS : S ∈ powersetCard (p+1) U) :
      ∑ i ∈ S, f i = ∑ i ∈ U, (if i ∈ S then (1:ℝ) else 0) * f i := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powersetCard.mp hS).1]
  unfold mass
  rw [sum_congr rfl hr,sum_comm,mul_sum]
  exact sum_congr rfl fun i hi => by rw [← sum_mul,← hit U p hi]; rfl

theorem average (U : Finset I) (p : ℕ) (f : I → ℝ) (u : ℝ)
    (hu : ∑ i ∈ U, f i = u*U.card) :
    mass U p (fun S => ∑ i ∈ S, f i) = (U.card.choose p:ℝ) * (u*p) := by
  cases p with
  | zero => simp [mass]
  | succ p =>
    have ha : ((U.card-1).choose p:ℝ) * U.card = (U.card.choose (p+1):ℝ) * (p+1:ℕ) := by
      have hh := random_sum U p (fun _ => (1:ℝ))
      simp only [sum_const,nsmul_eq_mul,mul_one] at hh
      rw [← hh]
      calc
        _ = mass U (p+1) (fun _ => (↑(p+1:ℕ):ℝ)) := by
          refine sum_congr rfl fun S hS => ?_
          simp [(mem_powersetCard.mp hS).2]
        _ = _ := by simp [mass,mul_add]
    rw [random_sum,hu]
    linarith only [congrArg (fun x => u*x) ha]

theorem jensen (U : Finset I) (p : ℕ) (f : I → ℝ) (u z : ℝ)
    (hu : ∑ i ∈ U, f i = u*U.card) :
    (U.card.choose p:ℝ) * |u*p-z| ≤
      mass U p (fun S => |(∑ i ∈ S, f i)-z|) := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (U.card.choose p)),← abs_mul,mul_sub,
    ← average U p f u hu]
  have hz : mass U p (fun _ => z) = (U.card.choose p:ℝ) * z := by
    simp only [mass,sum_const,nsmul_eq_mul,card_powersetCard]
  rw [← hz,mass,mass,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.average
#print axioms Kasumi.Grid.Deep.jensen
