import FiniteWidthCheck
import FiniteWidthJoint

/-! Exact executable compensation and the full additive uncertainty certificate for arbitrary list length. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {Y : List ℚ} {P Q : ℕ → ℚ} {δ : ℚ} {U : List ℝ}

def convertQ (n : ℕ) (δ : ℚ) (Y : List ℚ) (P Q : ℕ → ℚ) :=
  let C := (termsQ n δ).get
  let z := Lobe.reduced n C Y-Lobe.dot n C P
  let a := (Y.length:ℚ)*amount n δ+Lobe.dot n (fun j => |C j|) Q
  (z,a)

theorem exact_allowance (hn : 1≤n) (hd : (δ:ℝ)∈Ioo (0:ℝ) 1) :
    eligibleQ n δ=true ↔ IsLeast {A : ℝ | Offered n (δ:ℝ) A} ((amount n δ:ℚ):ℝ) := by
  rw [check_exact hn,lift_amount]
  exact ⟨optimal hn,fun h => (attainable hn hd).mp h.1⟩

theorem evalQ (n : ℕ) (δ y : ℚ) :
    (Lobe.dot (n+1) (termsQ n δ).get (fun i => y^i):ℝ)=(design n (δ:ℝ)).eval (y:ℝ) := by
  have hw : (design n (δ:ℝ)).natDegree≤n+1 :=
    (natDegree_C_mul_le ..).trans (zoom_width (potential_width ..) _)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw)]
  simp only [Lobe.dot,Rat.cast_sum,Rat.cast_mul,terms_exact,Rat.cast_pow]

theorem aggregateQ (n : ℕ) (δ : ℚ) (Y : List ℚ) :
    (Lobe.reduced n (termsQ n δ).get Y:ℝ)=
    testSum (Lobe.lifts Y) (fun x => (design n (δ:ℝ)).eval x) := by
  induction Y with
  | nil => simp [Lobe.reduced,testSum,Lobe.lifts]
  | cons y Y ih =>
    simp only [Lobe.reduced,List.map_cons,List.sum_cons,Rat.cast_add,evalQ] at ih ⊢
    rw [ih]
    rfl

theorem convertedQ (n : ℕ) (δ : ℚ) (Y : List ℚ) (P Q : ℕ → ℚ) :
    ((convertQ n δ Y P Q).1:ℝ)=Lobe.combine n (design n (δ:ℝ)) (Lobe.realSeq P) (Lobe.lifts Y) ∧
    ((convertQ n δ Y P Q).2:ℝ)=Y.length*amount n (δ:ℝ)+
      Lobe.surcharge n (design n (δ:ℝ)) (Lobe.realSeq Q) := by
  simp only [convertQ,Rat.cast_sub,aggregateQ,Lobe.combine,Rat.cast_add,Rat.cast_mul,
    Rat.cast_natCast,lift_amount,Lobe.dot,Rat.cast_sum,Rat.cast_abs,terms_exact,Lobe.realSeq,
    Lobe.lowerSum,Lobe.surcharge,and_self]

theorem digital (hn : 1≤n) (hc : eligibleQ n δ=true) (hd : Lobe.measured δ U (Lobe.lifts Y))
    (he : ∀ i≤n, |powers U i-P i|≤(Q i:ℝ)) :
    |powers U (n+1)-((convertQ n δ Y P Q).1:ℝ)|≤((convertQ n δ Y P Q).2:ℝ) := by
  have hv := (check_exact hn δ).mp hc
  have hu : U.length=Y.length := by simpa [Lobe.lifts] using List.Forall₂.length_eq hd
  rw [(convertedQ ..).1,(convertedQ ..).2,←hu]
  exact paid (design_monic hn hv.1) ((designed_iff hn hv.1).mpr hv) hd
    (H:=Lobe.realSeq P) (E:=Lobe.realSeq Q) he

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.exact_allowance
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.evalQ
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.aggregateQ
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.convertedQ
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.digital
