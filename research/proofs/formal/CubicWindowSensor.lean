import CubicWindowExecutable

/-! The rational report handles any list length. Its explicit price for uncertainty in the first two lower sums is a direct specialization of the generic correction. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {mode : Bool} {δ ε ξ : ℚ}

variable {U : List ℝ} {Y : List ℚ} {P Q : ℕ → ℚ}

def reportQ (mode : Bool) (δ ε : ℚ) (Y : List ℚ) (P Q : ℕ → ℚ) :=
  let a := 3/4-tune mode δ ε
  let out := (Y.map (raw mode δ ε)).sum-a*P 1+3*P 2/2
  let cost := Y.length*ε+|a| *Q 1+3*Q 2/2
  (out,cost)

theorem sum_rational (mode : Bool) (δ ε : ℚ) (Y : List ℚ) :
    ((Y.map (raw mode δ ε)).sum:ℝ)=
    totals (raw mode (δ:ℝ) (ε:ℝ)) (Lobe.lifts Y) := by
  induction Y with
  | nil => simp [totals,testSum,Lobe.lifts]
  | cons y Y ih =>
    have hs : Lobe.lifts (y::Y)=(y:ℝ)::Lobe.lifts Y := rfl
    simp only [totals,testSum,hs,List.map_cons,List.sum_cons,Rat.cast_add,cast_raw] at ih ⊢
    rw [ih]

theorem correction (D : ℝ) (H : ℕ → ℝ) :
    Lobe.lowerSum 2 (cubicCurve D) H=(3/4-D)*H 1-3*H 2/2 := by
  norm_num [Lobe.lowerSum,cubicCurve,Finset.sum_range_succ,coeff_add,coeff_sub,coeff_C_mul,
    coeff_X_pow,coeff_X]
  ring

theorem fee (D : ℝ) (H : ℕ → ℝ) :
    Lobe.surcharge 2 (cubicCurve D) H=|3/4-D| *H 1+3*H 2/2 := by
  norm_num [Lobe.surcharge,cubicCurve,Finset.sum_range_succ,coeff_add,coeff_sub,coeff_C_mul,
    coeff_X_pow,coeff_X,abs_div]
  ring

theorem report_cast (mode : Bool) (δ ε : ℚ) (Y : List ℚ) (P Q : ℕ → ℚ) :
    ((reportQ mode δ ε Y P Q).1:ℝ)=
      feedback 2 (cubicCurve (tune mode (δ:ℝ) (ε:ℝ)))
        (totals (raw mode (δ:ℝ) (ε:ℝ))) (Lobe.realSeq P) (Lobe.lifts Y) ∧
    ((reportQ mode δ ε Y P Q).2:ℝ)=Y.length*(ε:ℝ)+
      Lobe.surcharge 2 (cubicCurve (tune mode (δ:ℝ) (ε:ℝ))) (Lobe.realSeq Q) := by
  simp only [reportQ,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,
    Rat.cast_abs,sum_rational,cast_tune,feedback,correction,fee,Rat.cast_natCast,Lobe.realSeq]
  constructor <;> ring

theorem digital (ht : accepts mode δ ε=true) (hd : Lobe.measured δ U (Lobe.lifts Y))
    (he : ∀ i≤2, |powers U i-P i|≤(Q i:ℝ)) :
    |powers U 3-((reportQ mode δ ε Y P Q).1:ℝ)|≤((reportQ mode δ ε Y P Q).2:ℝ) := by
  obtain ⟨hp,ha⟩ := (accepts_exact ..).mp ht
  have hu : U.length=Y.length := by simpa [Lobe.lifts] using List.Forall₂.length_eq hd
  rw [(report_cast ..).1,(report_cast ..).2,←hu]
  exact additive_response (cubic_monic _) (signal_bound hp ha) hd
    (H:=Lobe.realSeq P) (E:=Lobe.realSeq Q) he

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.sum_rational
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.correction
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.fee
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.report_cast
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.digital
