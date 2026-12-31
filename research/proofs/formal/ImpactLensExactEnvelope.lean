import ImpactLensExactCommon
import ImpactLensExactDesign

/-! Convergent, entirely rational width certificates for one geometry shared across meshes and terminal velocities. The envelope resolution is independent of the physical time step. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open scoped Topology

variable {T p : ℝ} {n : ℕ}

def envelope (T : ℝ) (n : ℕ) := max 1 ((1/(1+T))^2/(1-implicitUnit T n^2))

theorem envelope_upper (hT : 0 < T) (hn : 0 < n) : worst T ≤ envelope T n := by
  have hh : 0 < meshStep T n := div_pos hT (Nat.cast_pos.mpr hn)
  have hp : 0 < implicitUnit T n := Relax.be_pos one_pos hh n
  have hi : implicitUnit T n < 1 := (implicit_bound hT hn).trans_lt
    ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hT))
  have hd : 0 < 1-implicitUnit T n^2 := sub_pos.mpr
    ((pow_lt_pow_left₀ hi hp.le (by decide : 2 ≠ 0)).trans_eq (one_pow _))
  have hu := ratio_sign hT hn
  rw [timeGain,div_lt_iff₀ (dissipated_pos hT),zero_mul] at hu
  exact max_le_max le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hd
    (sub_le_sub_left (sub_neg.mp hu).le _))

theorem implicit_limit (T : ℝ) :
    Tendsto (implicitUnit T) atTop (𝓝 (Relax.decay 1 0 T)) := by
  unfold implicitUnit Relax.be meshStep
  simpa only [Relax.decay,one_mul,one_div,zero_sub,Real.exp_neg]
    using (tendsto_one_plus_div_pow_exp T).inv₀ (Real.exp_ne_zero T)

theorem envelope_limit (hT : 0 < T) : Tendsto (envelope T) atTop (𝓝 (worst T)) :=
  tendsto_const_nhds.max (tendsto_const_nhds.div
    (tendsto_const_nhds.sub ((implicit_limit T).pow 2)) (dissipated_pos hT).ne')

def reserve (q u : ℚ) (n : ℕ) :=
  let r := 1/(1+u/n)^n
  let g := max 1 ((1/(1+u))^2/(1-r^2))
  (q+2)/g-2

theorem reserve_exact (q u : ℚ) (n : ℕ) :
    (reserve q u n : ℝ) = aperture q (envelope u n) := by
  simp [reserve,aperture,envelope,implicitUnit,Relax.be,meshStep,Rat.cast_max]

theorem conservative (q u : ℚ) (hq : 0 < (q:ℝ)) (hu : 0 < (u:ℝ)) (hn : 0 < n) :
    (reserve q u n : ℝ) ≤ aperture q (worst u) := by
  rw [reserve_exact]
  have hw : 0 < worst u := zero_lt_one.trans_le (le_max_left _ _)
  exact sub_le_sub (div_le_div_of_nonneg_left (by positivity) hw (envelope_upper hu hn)) le_rfl

theorem reserve_limit (q u : ℚ) (hu : 0 < (u:ℝ)) :
    Tendsto (fun n => (reserve q u n : ℝ)) atTop (𝓝 (aperture q (worst u))) := by
  have hw : 0 < worst u := zero_lt_one.trans_le (le_max_left _ _)
  simp only [reserve_exact]
  exact (tendsto_const_nhds.div (envelope_limit hu) hw.ne').sub_const 2

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.envelope_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.implicit_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.envelope_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.reserve_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.conservative
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.reserve_limit
