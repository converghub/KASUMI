import ImpactArmourBound

/-! A quantitative mixed entropy and rank-one margin. The estimate
also controls directions in which the thermal square vanishes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail CrystalStability
open Rail.Armour (pullFactor)

theorem dot_cs (a b : Vec) : (dot a b)^2 ≤ dot a a * dot b b := by
  simp only [dot,Fin.sum_univ_three]
  linarith only [sq_nonneg (a 0*b 1 - a 1*b 0),sq_nonneg (a 0*b 2 - a 2*b 0),
    sq_nonneg (a 1*b 2 - a 2*b 1)]

theorem inverse_norm {j J G M : ℝ} (hj : 0 < j) (hJ : j ≤ J) (hg : |G| ≤ M) (a : Vec) :
    let y : Vec := ![a 0 / J,a 1,a 2 - G*a 1]
    dot y y ≤ pullFactor j M * dot a a := by
  have h₀ : (a 0 / J)^2 ≤ pullFactor j M * (a 0)^2 := by
    have ha : 1 / J^2 ≤ pullFactor j M := by
      rw [div_le_iff₀ (sq_pos_of_pos (hj.trans_le hJ))]
      exact (Armour.inverse_stretch hj hJ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [div_pow,div_eq_inv_mul]
    rw [one_div] at ha
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h₁ : 2 + G^2 ≤ pullFactor j M :=
    (add_le_add_left (Armour.shear_square hg) 2).trans (le_max_right _ _)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (add_nonneg (sq_nonneg (a 1)) (sq_nonneg (a 2)))
  simp [dot,Fin.sum_univ_three]
  linarith only [h₀,h₂,Armour.pair_square (a 2) (a 1) (-G),sq_nonneg (a 2)]

theorem rate_bound {j J G M : ℝ} (hj : 0 < j) (hJ : j ≤ J) (hg : |G| ≤ M) (a b : Vec) :
    (jacRate (tilt J G) a b / J)^2 ≤ pullFactor j M * (dot a a * dot b b) := by
  let y : Vec := ![a 0 / J,a 1,a 2 - G*a 1]
  have he : jacRate (tilt J G) a b / J = dot y b := by
    have hn := (hj.trans_le hJ).ne'
    simp [Armour.volume_rate,y,dot,Fin.sum_univ_three]
    field_simp
    ring
  rw [he,←mul_assoc]
  exact (dot_cs y b).trans (mul_le_mul_of_nonneg_right (inverse_norm hj hJ hg a)
    (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)))

def combinedMargin {F : Type*} [Field F] [LinearOrder F] (m B H γ cv : F) :=
  min (m / (1 + 2*cv^2*(γ - 1)^2*B)) (H / (2*cv^2))

theorem combined_pos {m B H γ cv : ℝ} (hm : 0 < m) (hB : 0 < B) (hH : 0 < H)
    (hcv : 0 < cv) : 0 < combinedMargin m B H γ cv := by
  unfold combinedMargin
  positivity

theorem square_control {B n h cv r : ℝ} (hb : r^2 ≤ B*n)
    (hh : 1 ≤ h) (hcv : 0 < cv) (γ c : ℝ) :
    n + c^2 ≤ (1 + 2*cv^2*(γ-1)^2*B)*n + 2*cv^2*(c*h/cv - (γ-1)*r)^2 := by
  have h₁ : c^2 ≤ (c*h)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hh)
  have h₂ : (c*h)^2 ≤ 2*cv^2*((c*h/cv - (γ-1)*r)^2 + (γ-1)^2*r^2) := by
    have hsq := sq_nonneg (c*h/cv - 2*(γ-1)*r)
    have he : c*h = cv*(c*h/cv) := (mul_div_cancel₀ _ hcv.ne').symm
    calc
      _ = (cv*(c*h/cv))^2 := congrArg (· ^ 2) he
      _ ≤ _ := by linarith only [mul_nonneg (sq_nonneg cv) hsq]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*cv^2*(γ-1)^2 by positivity)]

theorem combined_bound {m B H γ cv n r h : ℝ} (hm : 0 < m) (hB : 0 < B) (hH : 0 < H)
    (hcv : 0 < cv) (hn : 0 ≤ n) (hb : r^2 ≤ B*n) (hh : 1 ≤ h) (c : ℝ) :
    combinedMargin m B H γ cv * (n + c^2) ≤ m*n + H*(c*h/cv - (γ-1)*r)^2 := by
  let w := combinedMargin m B H γ cv
  have hw : 0 < w := combined_pos hm hB hH hcv
  have h₁ : w * (1 + 2*cv^2*(γ-1)^2*B) ≤ m := (le_div_iff₀ (by positivity)).mp
    (min_le_left _ _)
  have h₂ : w * (2*cv^2) ≤ H := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply (mul_le_mul_of_nonneg_left (square_control hb hh hcv γ c) hw.le).trans
  rw [mul_add,←mul_assoc,←mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hn) (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.dot_cs
#print axioms Kasumi.Impact.Atlas.Reinforced.inverse_norm
#print axioms Kasumi.Impact.Atlas.Reinforced.rate_bound
#print axioms Kasumi.Impact.Atlas.Reinforced.combined_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.square_control
#print axioms Kasumi.Impact.Atlas.Reinforced.combined_bound
