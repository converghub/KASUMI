import DriftCost
import DeepFloorBudget
import DeepFloorInletGuide
import DeepFloorOceanGuide

noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Finset Real Large Extra

open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}
variable (K : Fleet D d) (S : ∀ j, Survey (K j).H (D.guide j) D.n e)
  (P : ∀ j, Pass (K j) D.z (D.R j) (D.T j) (Q j) (D.M j))


def basePrice (D : Plan) (d e : ℝ) (β : Bool → ℝ) :=
  2 * (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*exp (-d)) +
    D.n*128*5*4*exp (-e)) + ∑ j, β j

theorem expected_at (p : ℕ) (r : ℝ) {β : Bool → ℝ}
    (hβ : ∀ j, mass univ p ((P j).pay r) ≤ (Fintype.card Place).choose p * β j) :
    mass univ p (bill K S P r) ≤ (Fintype.card Place).choose p * basePrice D d e β := by
  let c := (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*exp (-d)) +
    D.n*128*5*4*exp (-e))
  have he (j : Bool) : mass univ p (fun A => fee K S P r A j) ≤
      (Fintype.card Place).choose p * (c+β j) := by
    unfold mass fee
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    refine (add_le_add (add_le_add (add_le_add ((K j).H.sum p) ((K j).V.sum p))
      (Markers.moment (S j) p)) (hβ j)).trans_eq ?_
    unfold c
    ring
  unfold mass bill
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) fun j _ => he j).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool]
  unfold c basePrice
  push_cast
  ring


theorem slab_at {δ : ℝ} (v : D.Valid Q) (p : ℕ) (hz : |drift 128 80 p| ≤ D.z)
    (hδ : mass univ p (bill K S P (drift 128 80 p / D.z)) ≤
      (Fintype.card Place).choose p * δ) :
    Slab (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) D.reports p
      (weights (intercept D) (rise D)) (offset (intercept D) (rise D)) δ := by
  let r := drift 128 80 p / D.z
  have hr : |r| ≤ 1 := by
    rw [show r = drift 128 80 p / D.z from rfl,abs_div,abs_of_pos v.pos]
    exact (div_le_one v.pos).mpr hz
  refine ⟨bill K S P r,hδ,fun A ha =>
      ⟨sum_nonneg (fun j _ => fee_pos K S P _ A j),fun hc => ⟨target_sum D A,?_⟩⟩⟩
  have hf (j : Bool) := lt_of_le_of_lt (single_le_sum (s:=univ)
    (f:=fee K S P r A) (fun j _ => fee_pos K S P r A j) (mem_univ j)) hc
  have ht (j : Bool) : (K j).H.invoice A < 1 ∧ (K j).V.invoice A < 1 ∧
      Markers.cost (S j) A < 1 ∧ (P j).pay r A < 1 := by
    have hh := (K j).H.positive A
    have hv := (K j).V.positive A
    have hs := Markers.pos (S j) A
    have hp := (P j).nonneg r A
    specialize hf j
    unfold fee at hf
    exact ⟨by linarith only [hv,hs,hp,hf],by linarith only [hh,hs,hp,hf],
      by linarith only [hh,hv,hp,hf],by linarith only [hh,hv,hs,hf]⟩
  have hz' : |drift 128 80 A.card| ≤ D.z := by rw [ha]; exact hz
  have he : ratio D A = r := by rw [ratio,ha]
  let J : Adjusted K A Q := fun j => by
    rw [he]
    exact Classical.choice ((P j).support r A hr hz' (ht j).1 (ht j).2.1 (ht j).2.2.2)
  exact eligible K A J v S (fun j => (ht j).1) (fun j => (ht j).2.2.1) hz'


open Chart

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

def bank : ∀ j, Survey (family j).H (record.plan.guide j) record.plan.n 20 := by
  intro j
  cases j
  · exact Ocean.survey
  exact Inlet.survey

def toll (x : ℕ) (j : Bool) : ℝ :=
  if j then 128*80*(subtotal Inlet.rays 5 x/(unit:ℝ))/7
  else 128*80*(subtotal Ocean.rays 5 x/(unit:ℝ))/5

theorem payable (x : ℕ) (hx : x ≤ 86) (p : ℕ) (j : Bool) :
    mass univ p ((budget j).pay (ratioAt x)) ≤ (Fintype.card Place).choose p * toll x j := by
  cases j
  · change mass univ p (fun A => (∑ y, Gale.charge Ocean.kernel
      (1+8398437500/1000000000000) (2267906000000/1000000000000-5/128)
      (2683913000000/1000000000000-1/16) (1/10) (ratioAt x*(1/10)) 5 A y)/5) ≤
      _ * (128*80*(subtotal Ocean.rays 5 x/(unit:ℝ))/5)
    rw [show (1:ℝ)+8398437500/1000000000000=5163/5120 by norm_num,
      show (2267906000000/1000000000000:ℝ)-5/128=4457687/2000000 by norm_num,
      show (2683913000000/1000000000000:ℝ)-1/16=2621413/1000000 by norm_num]
    unfold mass
    rw [← sum_div,← mul_div_assoc (((Fintype.card Place).choose p:ℕ):ℝ)]
    have ho := Ocean.profile x hx p
    simp only [Nat.cast_ofNat] at ho
    exact div_le_div_of_nonneg_right ho (show (0:ℝ) ≤ 5 by norm_num)
  change mass univ p (fun A => (∑ y, Gale.charge Inlet.kernel
    (1+8398437500/1000000000000) (1230535000000/1000000000000-7/128)
    (5236317000000/1000000000000-7/80) (13/5) (ratioAt x*(13/5)) 5 A y)/7) ≤
    _ * (128*80*(subtotal Inlet.rays 5 x/(unit:ℝ))/7)
  rw [show (1:ℝ)+8398437500/1000000000000=5163/5120 by norm_num,
    show (1230535000000/1000000000000:ℝ)-7/128=470339/400000 by norm_num,
    show (5236317000000/1000000000000:ℝ)-7/80=5148817/1000000 by norm_num]
  unfold mass
  rw [← sum_div,← mul_div_assoc (((Fintype.card Place).choose p:ℕ):ℝ)]
  have hi := Inlet.profile x hx p
  simp only [Nat.cast_ofNat] at hi
  exact div_le_div_of_nonneg_right hi (show (0:ℝ) ≤ 7 by norm_num)

theorem price_le (x : ℕ) : basePrice record.plan 19 20 (toll x) ≤ rate x := by
  have hv := show Real.exp (-(19)) ≤ (11205687/2000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have ht := show Real.exp (-(20)) ≤ (2061181/1000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  rw [basePrice,Fintype.sum_bool]
  change 2 * (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*Real.exp (-19)) +
    ((26:ℕ):ℝ)*128*5*4*Real.exp (-20)) + (toll x true + toll x false) ≤ rate x
  norm_num [rate,denBill,rowFee,toll,unit] at hv ht ⊢
  linarith only [hv,ht]

theorem funded (x : ℕ) (hx : x ≤ 86) :
    Slab (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) record.plan.reports (5077+x)
      (weights (intercept record.plan) (rise record.plan))
      (offset (intercept record.plan) (rise record.plan)) (rate x) := by
  apply slab_at family bank budget valid _ (range_bound x hx)
  have he : drift 128 80 (5077+x) / record.plan.z = ratioAt x := by
    change drift 128 80 (5077+x) / (8398437500/1000000000000) = ratioAt x
    norm_num [drift,ratioAt]
    ring
  rw [he]
  exact (expected_at family bank budget _ _ (payable x hx _)).trans
    (mul_le_mul_of_nonneg_left (price_le x) (Nat.cast_nonneg _))

end Kasumi.Grid.Deep.Tide.Profile
#print axioms Kasumi.Grid.Deep.Tide.Profile.funded
