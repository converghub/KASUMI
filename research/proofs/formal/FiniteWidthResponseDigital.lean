import FiniteWidthResponseJoint

/-! The executable rational rule evaluates the monic correction at two clipped points per raw observation, with independent error accounting for the lower sums. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {Y : List ℚ} {P Q : ℕ → ℚ} {δ : ℚ} {U : List ℝ}

def admissibleQ (n : ℕ) (δ : ℚ) := eligibleQ n (2*δ)

def centeredQ (n : ℕ) (δ : ℚ) (Y : List ℚ) (P Q : ℕ → ℚ) :=
  let C := (termsQ n (2*δ)).get
  let l := Lobe.reduced n C (Y.map (leftEnd δ))
  let r := Lobe.reduced n C (Y.map (rightEnd δ))
  let z := (l+r)/2-Lobe.dot n C P
  let a := (Y.length:ℚ)*radius n δ+Lobe.dot n (fun j => |C j|) Q
  (z,a)

theorem centered_test (hn : 1≤n) (δ : ℚ) :
    admissibleQ n δ=true ↔ Eligible n (2*(δ:ℝ)) := by
  rw [admissibleQ,check_exact hn,Rat.cast_mul,Rat.cast_ofNat]

theorem lift_radius (n : ℕ) (δ : ℚ) : ((radius n δ:ℚ):ℝ)=radius n (δ:ℝ) := by
  simp only [radius,Rat.cast_div,lift_amount,Rat.cast_mul,Rat.cast_ofNat]

theorem centered_sum (n : ℕ) (δ : ℚ) (Y : List ℚ) :
    ((Lobe.reduced n (termsQ n (2*δ)).get (Y.map (leftEnd δ))+
      Lobe.reduced n (termsQ n (2*δ)).get (Y.map (rightEnd δ)) : ℚ):ℝ)/2=
      centered n (δ:ℝ) (Lobe.lifts Y) := by
  rw [Rat.cast_add,aggregateQ,aggregateQ,Rat.cast_mul,Rat.cast_ofNat]
  induction Y with
  | nil => simp [centered,totals,Lobe.lifts,testSum]
  | cons y Y ih =>
    have hcons : ∀ (t : ℚ) (T : List ℚ), Lobe.lifts (t::T)=(t:ℝ)::Lobe.lifts T := by intros;rfl
    simp only [centered,totals,hcons,testSum,List.map_cons,List.sum_cons,endpoints,
      leftEnd,rightEnd,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_sub,
      Rat.cast_add] at ih ⊢
    linarith only [ih]

theorem centered_cast (n : ℕ) (δ : ℚ) (Y : List ℚ) (P Q : ℕ → ℚ) :
    ((centeredQ n δ Y P Q).1:ℝ)=feedback n (design n (2*(δ:ℝ))) (centered n δ)
      (Lobe.realSeq P) (Lobe.lifts Y) ∧
    ((centeredQ n δ Y P Q).2:ℝ)=Y.length*radius n (δ:ℝ)+
      Lobe.surcharge n (design n (2*(δ:ℝ))) (Lobe.realSeq Q) := by
  constructor
  · rw [centeredQ,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,centered_sum,feedback]
    simp only [Lobe.lowerSum,Lobe.dot,Rat.cast_sum,Rat.cast_mul,terms_exact,Rat.cast_ofNat,
      Lobe.realSeq]
  simp only [centeredQ,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,lift_radius,Lobe.dot,
    Rat.cast_sum,Rat.cast_abs,terms_exact,Rat.cast_ofNat,Lobe.realSeq,Lobe.surcharge]

theorem centered_digital (hn : 1≤n) (hc : admissibleQ n δ=true) (hd : Lobe.measured δ U (Lobe.lifts Y))
    (he : ∀ i≤n, |powers U i-P i|≤(Q i:ℝ)) :
    |powers U (n+1)-((centeredQ n δ Y P Q).1:ℝ)|≤((centeredQ n δ Y P Q).2:ℝ) := by
  have hv := (centered_test hn δ).mp hc
  have hu : U.length=Y.length := by simpa [Lobe.lifts] using List.Forall₂.length_eq hd
  rw [(centered_cast ..).1,(centered_cast ..).2,←hu]
  exact additive_response (design_monic hn hv.1) (response_formula hn hv) hd
    (H:=Lobe.realSeq P) (E:=Lobe.realSeq Q) he

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_test
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lift_radius
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sum
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_cast
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_digital
