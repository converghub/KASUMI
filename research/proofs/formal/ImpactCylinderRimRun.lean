import ImpactCylinderRimNormalize
import ImpactCylinderRimEight

/-! A stopped implicit step on the physically normalized interstream drag
mode. No approximation of the other modes is assumed. Their omission is
part of the spatial and reduced-model channel. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control CompareFV

def stoppedMode (u h : ℝ) := Relax.stopped u h (Relax.fraction h)
def meshStep (T : ℝ) (N : ℕ) := T / N

def allocation (T a b : ℝ) (N : ℕ) :=
  let u := amplitude r a b
  let h := meshStep T N
  Balance.allocation Relax.scheme (Relax.curve u 0) (Relax.grid 0 h)
    (Relax.track u (Relax.be u h)) (Relax.track u (stoppedMode u h)) N 0 T
    (report r f c v T a b)

def refinement (u T : ℝ) (N : ℕ) := 2 * Relax.width u * u * T ≤ N

variable {r c} {T a b h u : ℝ} {N : ℕ}

theorem fine_steps (u T : ℝ) : ∃ n, ∀ N ≥ n, refinement u T N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * Relax.width u * u * T)
  exact ⟨n,fun _ h => hn.le.trans (Nat.cast_le.mpr h)⟩

theorem refine_bound (hu : 0 < u) (hT : 0 < T) (hr : refinement u T N) :
    0 < N ∧ 0 < meshStep T N ∧ 2 * Relax.width u * u * meshStep T N ≤ 1 := by
  have hw := Relax.width_pos u
  have hn : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hr
  refine ⟨Nat.cast_pos.mp hn,div_pos hT hn,?_⟩
  rw [meshStep,←mul_div_assoc,div_le_one hn]
  exact hr

theorem last_step (hn : 0 < N) : Relax.grid 0 (meshStep T N) N = T := by
  rw [Relax.grid,meshStep,zero_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

theorem comparison (hu : 0 < u) (hT : 0 < T) (hr : refinement u T N) :
    let h := meshStep T N
    let z := stoppedMode u h
    Trial Relax.gas Relax.scheme (Relax.curve u 0) (Relax.grid 0 h)
      (Relax.track u (Relax.be u h)) (Relax.track u z) N 0 T ∧
    FVTube.Checked Relax.gas Relax.scheme (Relax.grid 0 h) N (Relax.track u z) (Relax.plan u) ∧
    ∀ k < N, 0 < Relax.residual h (z k) (z (k+1)) := by
  obtain ⟨hn,hh,hs⟩ := refine_bound hu hT hr
  have hw := Relax.witness 0 hu hh hs N
  rw [last_step hn] at hw
  exact hw

theorem signed_lags (hu : 0 < u) (hT : 0 < T) (hr : refinement u T N) :
    let h := meshStep T N
    Relax.decay u 0 T ^ 2 - Relax.be u h N ^ 2 < 0 ∧
    Relax.be u h N ^ 2 - stoppedMode u h N ^ 2 < 0 := by
  obtain ⟨hn,hh,_⟩ := refine_bound hu hT hr
  have he := Relax.strict_time 0 hu hh hn
  rw [last_step hn] at he
  exact ⟨he,sub_neg.mpr (pow_lt_pow_left₀
    (Relax.stopped_lag hu hh (Relax.fraction_bounds hh).1 hn)
    (Relax.be_pos hu hh N).le (by decide))⟩

theorem channel_values (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) (hr : refinement (amplitude r a b) T N) :
    let u := amplitude r a b
    let h := meshStep T N
    let m := report r f c v T a b
    let x := allocation r f c v T a b N
    x 5 = m.drag ∧ x 6 = Relax.decay u 0 T ^ 2 - Relax.be u h N ^ 2 ∧
    x 7 = Relax.be u h N ^ 2 - stoppedMode u h N ^ 2 := by
  intro u h m x
  obtain ⟨tr,checked,_⟩ := comparison (amplitude_positive r hb.ordered) hT hr
  obtain ⟨_,_,_,hx,hy,hz,_⟩ := eight_in_band f v hb hT ht tr checked
    (fun _ _ => ⟨_,rfl⟩) (fun _ _ => ⟨_,rfl⟩)
  rw [stored_constant f c v hD,tr.initial.2] at hx
  rw [show m.drag = _ from drag_exact f v c hD hb.ordered hT]
  unfold x allocation
  rw [hx,hy,hz]
  simp only [Relax.track,Relax.curve,Relax.energy,Relax.initial_decay,h,u]
  refine ⟨by ring,by ring,by ring⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.fine_steps
#print axioms Kasumi.Impact.Atlas.Cylinder.refine_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.last_step
#print axioms Kasumi.Impact.Atlas.Cylinder.comparison
#print axioms Kasumi.Impact.Atlas.Cylinder.signed_lags
#print axioms Kasumi.Impact.Atlas.Cylinder.channel_values
