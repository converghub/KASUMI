import DeepFloorPermitWind
import DeepFloorReject

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}


variable (K : Fleet D d) (S : ∀ j, Survey (K j).H (D.guide j) D.n e)
  (P : ∀ j, Pass (K j) D.z (D.R j) (D.T j) (Q j) (D.M j))

def fee (r : ℝ) (A : Finset Place) (j : Bool) :=
  ((K j).H.invoice A + (K j).V.invoice A) + Markers.cost (S j) A + (P j).pay r A

def price (e : ℝ) :=
  2 * (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*exp (-d)) +
    D.n*128*5*4*exp (-e)) + ∑ j, (P j).rate

def bill (r : ℝ) (A : Finset Place) := ∑ j, fee K S P r A j

theorem fee_pos (r : ℝ) (A : Finset Place) (j : Bool) :
    0 ≤ fee K S P r A j := add_nonneg (add_nonneg
      (add_nonneg (Wave.positive ..) (Wave.positive ..)) (Markers.pos ..)) (Pass.nonneg ..)

theorem expected (p : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    mass univ p (bill K S P r) ≤ (Fintype.card Place).choose p * price K P e := by
  let c := (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*exp (-d)) +
    D.n*128*5*4*exp (-e))
  have he (j : Bool) : mass univ p (fun A => fee K S P r A j) ≤
      (Fintype.card Place).choose p * (c+(P j).rate) := by
    unfold mass fee
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    refine (add_le_add (add_le_add (add_le_add ((K j).H.sum p) ((K j).V.sum p))
      (Markers.moment (S j) p)) ((P j).moment r hr p)).trans_eq ?_
    unfold c
    ring
  unfold mass bill
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) fun j _ => he j).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool]
  unfold c price
  push_cast
  ring

include S in
theorem supply {δ : ℝ} (v : D.Valid Q) (hδ : price K P e ≤ δ) :
    Supply D δ := by
  intro p hz
  let r := drift 128 80 p / D.z
  have hr : |r| ≤ 1 := by
    rw [show r = drift 128 80 p / D.z from rfl,abs_div,abs_of_pos v.pos]
    exact (div_le_one v.pos).mpr hz
  refine ⟨bill K S P r,(expected K S P p hr).trans
    (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)),fun A ha =>
      ⟨sum_nonneg (fun j _ => fee_pos K S P _ A j),fun hc => ?_⟩⟩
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
  have hz' : |drift 128 80 A.card| ≤ D.z := by rwa [ha]
  have he : ratio D A = r := by rw [ratio,ha]
  let J : Adjusted K A Q := fun j => by
    rw [he]
    exact Classical.choice ((P j).support r A hr hz' (ht j).1 (ht j).2.1 (ht j).2.2.2)
  exact eligible K A J v S (fun j => (ht j).1) (fun j => (ht j).2.2.1) hz'

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.expected
#print axioms Kasumi.Grid.Deep.Tide.supply
