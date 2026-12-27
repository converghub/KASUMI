import MedianHeatCast

/-! Bisection with a rational score captures the exact maximizing split and yields a certified interval for the maximum. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {C Q W E Z A H T : ℚ}

def cut (C Q x : ℚ) := decide (0≤score C Q x)
def locate (C Q : ℚ) (j : ℕ) := Transfer.Compact.find (cut C Q) (1/2) j
def bounds (C Q : ℚ) (j : ℕ) :=
  let P := locate C Q j
  (span C Q P.1,bound C Q P.1 P.2)

theorem cut_correct (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2)) :
    Transfer.Compact.Oracle (1/2) (splitAt C Q) (cut C Q) := by
  intro y hl hr
  have hs : (y:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨Rat.cast_nonneg.mpr hl,by linarith only [(cast_half y).mpr hr]⟩
  rw [cut,decide_eq_true_eq,←Rat.cast_nonneg (K:=ℝ),score_cast,score_order hc hq hs]

theorem locate_valid (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2)) (j : ℕ) :
    Transfer.Compact.Fits (1/2) (splitAt C Q) j (locate C Q j) := by
  have hr := (split_root hc hq).1
  exact Transfer.Compact.fits ⟨hq.1.trans hr.1,by simpa using hr.2⟩ (cut_correct hc hq) j

theorem certified (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2)) (j : ℕ) :
    ((bounds C Q j).1:ℝ)≤peak C Q ∧ peak C Q≤((bounds C Q j).2:ℝ) ∧
    ((bounds C Q j).2:ℝ)-(bounds C Q j).1≤(quantum j:ℝ)*kernel (C:ℝ) C 0 := by
  have h := locate_valid hc hq j
  have ht := enclosure hc hq (Rat.cast_nonneg.mpr h.low) h.near h.far
  dsimp only [bounds]
  rw [span_cast,bound_cast]
  have hu : (locate C Q j).2-(locate C Q j).1≤quantum j := by
    apply h.size.trans
    simp only [quantum,div_pow,one_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hx : ((locate C Q j).2:ℝ)-(locate C Q j).1≤(quantum j:ℝ) := by exact_mod_cast hu
  have hy := mul_le_of_le_one_left (sub_nonneg.mpr (h.near.trans h.far)) (unit_of_half hq).2
  exact ⟨ht.1,ht.2.1,ht.2.2.trans (mul_le_mul_of_nonneg_right (hy.trans hx)
    (kernel_pos hc hc le_rfl).le)⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.cut_correct
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.locate_valid
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.certified
