import PressureWorkStorage

/-! The signed face term admits exact scaled accumulation without division by each density. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

variable (f : Vec E)
def WorkBand (P D lo : ℝ) (q : Vec V) :=
  signed g u p f-P/2 ≤ stored g u p f-value g u q ∧
  stored g u p f-value g u q ≤ signed g u p f+D/2-lo

variable {P D lo : ℝ} {q : Vec V}

theorem work_band (hq : Solves g u q) (hp : energy g (p-q) ≤ P)
    (hd : sqN (R g) (defect g u p f) ≤ D) (hl : lo ≤ gap g p q) :
    WorkBand g u p f P D lo q := by
  rw [WorkBand,work_identity g u p f hq]
  rw [energy_swap] at hp
  rw [gap] at hl ⊢
  constructor
  · linarith only [hp,sq_nonnegative (defect g u p f) (R_nn g)]
  linarith only [hd,hl]

theorem work_sign (hb : WorkBand g u p f P D lo q) :
    (0 < signed g u p f-P/2 → value g u q < stored g u p f) ∧
    (signed g u p f+D/2-lo < 0 → stored g u p f < value g u q) :=
  ⟨fun h => sub_pos.mp (h.trans_le hb.1),fun h => sub_neg.mp (hb.2.trans_lt h)⟩

theorem lower_if (hq : Solves g u q) (he : sqN (R g) (defect g u p f)=0) :
    stored g u p f ≤ value g u q := by
  have hz : defect g u p f=0 := by
    by_contra hn
    exact (sq_pos _ _ (R_pos g) hn).ne' he
  rw [(zero_defect ..).mp hz,perfect]
  exact sub_nonneg.mp (by rw [maximizer g u p hq]; exact div_nonneg (energy_nn ..) zero_le_two)

omit [Fintype V] in
theorem harmonic_signed {rho : Vec V} (hh : Harmonic g rho) :
    signed g u p f = -∑ e, f e*
      ((rho (g.src e)+rho (g.dst e))/2*(f e-u e)+G g p e) := by
  simp only [signed_formula,inv_weight g hh]

omit [Fintype V] in
theorem integer_signed {rho : Vec V} (hh : Harmonic g rho) (L M : ℝ) :
    2*M*L^2*signed g u p f =
      -∑ e, L*f e*((M*rho (g.src e)+M*rho (g.dst e))*(L*f e-L*u e)+
        2*M*(L*p (g.dst e)-L*p (g.src e))) := by
  rw [harmonic_signed g u p f hh,mul_neg,mul_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [grad]
  ring

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.work_band
#print axioms Kasumi.PressureWork.work_sign
#print axioms Kasumi.PressureWork.lower_if
#print axioms Kasumi.PressureWork.harmonic_signed
#print axioms Kasumi.PressureWork.integer_signed
