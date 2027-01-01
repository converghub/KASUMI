import release_root
import transmission_shear

/-! No sign convention is imposed on the stretch jump in a solid.
Its orientation and the sign of the trapezoidal work defect both matter. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def axialWave (a b v : ℝ) : Front :=
  ⟨⟨solid,P b,v+(a-b)*S a b⟩,⟨solid,P a,v⟩,0,S a b,S a b*loss solid (P a) (P b)⟩

theorem solid_loss {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    loss solid (P a) (P b) = (a-b)^3 * (1/(2*a^2*b^2)-(a+b)) := by
  rw [loss_formula solid (load ha) (load hb),recovered ha,recovered hb]
  norm_num [solid]

theorem release_positive {a z : ℝ} (ha : a ∈ Icc 0.6 0.68) (hz : z ∈ Icc 0.978 0.982) :
    0 < loss solid (P a) (P z) := by
  have h : a ∈ Ioc (0:ℝ) 1 := ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hp := h.1
  have hq := (post hz).1.1
  rw [solid_loss h (post hz).1]
  have hs : 1/(2*a^2*z^2) ≤ 1/(2*0.6^2*0.978^2) := by
    obtain ⟨_,_⟩ := ha
    obtain ⟨_,_⟩ := hz
    gcongr
  have hj : a-z < 0 := by linarith only [hz.1,ha.2]
  have hn : (a-z)^3 < 0 := by
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hj.ne) hj
  exact mul_pos_of_neg_of_neg hn (by linarith only [hs,ha.1,hz.1])

theorem leading_positive {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0 < loss solid (P x) (P y) := by
  have h : y ∈ Ioc (0:ℝ) 1 := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hp := h.1
  rw [solid_loss start_stretch h,x]
  have hs : 1/(2*0.68^2*0.601^2) ≤ 1/(2*0.68^2*y^2) := by
    have := hy.2
    gcongr
  exact mul_pos (pow_pos (by linarith only [hy.2]) 3) (by linarith only [hy.2,hs])

theorem axial_fits {a b : ℝ} (ha : a ∈ Icc 0.6 1) (hb : b ∈ Icc 0.6 1)
    (h : 0 < loss solid (P a) (P b)) (v : ℝ) :
    Fits (axialWave a b v) ∧ 0 < (axialWave a b v).heat := by
  have hr := recovered (a := a) ⟨by linarith only [ha.1],ha.2⟩
  have hl := recovered (a := b) ⟨by linarith only [hb.1],hb.2⟩
  have hs : 0 < S a b := Real.sqrt_pos.mpr (secant_pos ha.1 hb.1)
  have hk := S_sq ha.1 hb.1
  have hd : solid.rho = 2 := rfl
  refine ⟨⟨?_,?_,?_,(mul_pos hs h).le⟩,mul_pos hs h⟩
  · simp only [axialWave,stretch,hr,hl]; ring
  · simp only [axialWave,momentum,hd]
    linear_combination -hk
  · simp only [axialWave,energy,stretch,loss,hr,hl,hd]
    linear_combination -(v+(a-b)*S a b/2) * hk

def middle (b : Branch) := U+(x-b.val)*S x b.val
def retreat (b : Branch) := axialWave b.val (root b) (middle b)
def leading (b : Branch) := axialWave x b.val U
def back (b : Branch) := reflected water 1 (contactP b) 0 0

theorem retreat_ok (b : Branch) : Fits (retreat b) ∧ 0 < (retreat b).heat := by
  have h := zone b
  have k := bracket b
  exact axial_fits ⟨h.1,by linarith only [h.2]⟩ ⟨by linarith only [k.1],by linarith only [k.2]⟩
    (release_positive h k) _

theorem leading_ok (b : Branch) (hy : b.val ≠ x) : Fits (leading b) ∧ 0 < (leading b).heat := by
  have h := b.property.resolve_left hy
  exact axial_fits (by norm_num [x]) ⟨h.1,by linarith only [h.2]⟩ (leading_positive h) _

theorem back_ok (b : Branch) : Fits (back b) ∧ 0 < (back b).heat := by
  have hp : 1 < contactP b := (post (bracket b)).2.1
  have hc : 4*water.mu ≤ 3 := by norm_num [water]
  exact ⟨reflected_fit water hc le_rfl hp 0 0,mul_pos (rankine_hugoniot water le_rfl hp).1
    (dissipates water hc le_rfl hp)⟩

theorem wave_speeds (b : Branch) : -1 < (back b).d ∧ (back b).d < 0 ∧
    0 < (retreat b).d ∧ (retreat b).d < 2.04 ∧ (b.val ≠ x → 2.06 < (leading b).d) := by
  have hp := (post (bracket b)).2
  refine ⟨neg_lt_neg (water_lax hp.1 hp.2).2.2,neg_neg_of_pos
    (rankine_hugoniot water le_rfl hp.1).1,?_,?_,?_⟩
  · exact Real.sqrt_pos.mpr (secant_pos (zone b).1 (by linarith only [(bracket b).1]))
  · change S b.val (root b) < _
    rcases b.property with h|h
    · rw [h]
      linarith only [(direct_speed (bracket b)).2]
    · linarith only [(split_enclosure h (bracket b)).2.2]
  · intro h
    change _ < S x b.val
    linarith only [(split_enclosure (b.property.resolve_left h) (bracket b)).1.1]

end Kasumi.Release
end
#print axioms Kasumi.Release.solid_loss
#print axioms Kasumi.Release.release_positive
#print axioms Kasumi.Release.leading_positive
#print axioms Kasumi.Release.axial_fits
#print axioms Kasumi.Release.retreat_ok
#print axioms Kasumi.Release.leading_ok
#print axioms Kasumi.Release.back_ok
#print axioms Kasumi.Release.wave_speeds
