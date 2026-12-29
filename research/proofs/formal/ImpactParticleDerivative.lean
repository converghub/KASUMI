import ImpactParticleMap

/-! Actual time and material derivatives are obtained by restricting the
same map to each open side of the moving shock. The transverse profile
may affect either the axial speed or the accumulated shear. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set Filter
open scoped Topology

variable (p : ParticleData) (j : Bool) (t : ℝ) (Y : Vec)

def branchScale := if j then p.m⁻¹ else 1

def trackBranch : Vec :=
  ![p.D * t + branchScale p j * crossingLabel p t Y,Y 1,Y 2 + p.H t (Y 1)]

theorem track_left (h : crossingLabel p t Y ≤ 0) :
    track p t Y = trackBranch p false t Y := by
  simp [track,trackBranch,squeeze,h,branchScale]

theorem track_right (h : 0 ≤ crossingLabel p t Y) :
    track p t Y = trackBranch p true t Y := by
  rcases h.eq_or_lt with e|e
  · simp [track,trackBranch,squeeze,←e]
  simp [track,trackBranch,squeeze,not_le.mpr e,branchScale,div_eq_mul_inv,mul_comm]

theorem track_local (h : crossingLabel p t Y ≠ 0) :
    (fun w : ℝ × Vec => track p w.1 w.2) =ᶠ[𝓝 (t,Y)]
      (fun w => trackBranch p (crossingSide p t Y) w.1 w.2) := by
  have ha := (crossing_continuous p).continuousAt (x := (t,Y))
  have hz : ContinuousAt (fun _ : ℝ × Vec => (0 : ℝ)) (t,Y) := continuousAt_const
  rcases lt_or_gt_of_ne h with l|r
  · rw [crossingSide,if_pos l.le]
    filter_upwards [ha.eventually_lt hz l] with w hw
    exact track_left p _ _ hw.le
  rw [crossingSide,if_neg (not_le.mpr r)]
  filter_upwards [hz.eventually_lt ha r] with w hw
  exact track_right p _ _ hw.le

def trackVelocity (v : ℝ) : Vec :=
  axial (p.D + branchScale p j * p.A (Y 1)) v

theorem branch_derivative {v : ℝ} (ht : HasDerivAt (fun s => p.H s (Y 1)) v t) :
    HasDerivAt (fun s => trackBranch p j s Y) (trackVelocity p j Y v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun s => p.D * s + branchScale p j * (Y 0 + p.A (Y 1) * s))
      (p.D + branchScale p j * p.A (Y 1)) t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul p.D).add
      ((((hasDerivAt_id' t).const_mul (p.A (Y 1))).const_add (Y 0)).const_mul (branchScale p j))
  · exact hasDerivAt_const t (Y 1)
  exact ht.const_add (Y 2)

theorem track_derivative {v : ℝ} (h : crossingLabel p t Y ≠ 0)
    (ht : HasDerivAt (fun s => p.H s (Y 1)) v t) :
    HasDerivAt (fun s => track p s Y) (trackVelocity p (crossingSide p t Y) Y v) t := by
  have hc : ContinuousAt (fun s : ℝ => (s,Y)) t := by fun_prop
  exact (branch_derivative p _ t Y ht).congr_of_eventuallyEq
    ((track_local p t Y h).comp_tendsto hc)

def particleProj (k : Axis) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj k

def trackLinear (J t a g : ℝ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi ![J • (particleProj 0 + t • (a • particleProj 1)),
    particleProj 1,particleProj 2 + g • particleProj 1]

def trackTensor (J t a g : ℝ) : Mat := ![![J,J * (t * a),0],![0,1,0],![0,g,1]]

def entries (L : Vec →L[ℝ] Vec) : Mat := fun k l => L (Pi.single l 1) k

theorem track_entries (J t a g : ℝ) :
    entries (trackLinear J t a g) = trackTensor J t a g := by
  funext k l
  fin_cases k <;> fin_cases l <;>
    simp +decide [entries,trackLinear,trackTensor,particleProj,Pi.single_apply]

theorem track_jac (J t a g : ℝ) : jac (trackTensor J t a g) = J := by
  simp [jac,trackTensor,Matrix.det_fin_three]

theorem branch_fderivative {a g : ℝ} (ha : HasDerivAt p.A a (Y 1))
    (hg : HasDerivAt (p.H t) g (Y 1)) :
    HasFDerivAt (trackBranch p j t) (trackLinear (branchScale p j) t a g) Y := by
  let π := particleProj
  have coord (i : Axis) : HasFDerivAt (fun Z : Vec => Z i) (π i) Y :=
    hasFDerivAt_apply i Y
  apply (hasFDerivAt_pi (φ := fun i Z => trackBranch p j t Z i)).mpr
  intro k
  fin_cases k
  · exact (((coord 0).add ((ha.comp_hasFDerivAt Y (coord 1)).mul_const t)).const_mul
      (branchScale p j)).const_add (p.D * t)
  · exact coord 1
  exact (coord 2).add (hg.comp_hasFDerivAt Y (coord 1))

theorem track_fderivative {a g : ℝ} (h : crossingLabel p t Y ≠ 0)
    (ha : HasDerivAt p.A a (Y 1)) (hg : HasDerivAt (p.H t) g (Y 1)) :
    HasFDerivAt (track p t)
      (trackLinear (branchScale p (crossingSide p t Y)) t a g) Y := by
  have hc : ContinuousAt (fun Z : Vec => (t,Z)) Y := by fun_prop
  exact (branch_fderivative p _ t Y ha hg).congr_of_eventuallyEq
    ((track_local p t Y h).comp_tendsto hc)

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.track_left
#print axioms Kasumi.Impact.Atlas.Rail.track_right
#print axioms Kasumi.Impact.Atlas.Rail.track_local
#print axioms Kasumi.Impact.Atlas.Rail.branch_derivative
#print axioms Kasumi.Impact.Atlas.Rail.track_derivative
#print axioms Kasumi.Impact.Atlas.Rail.track_entries
#print axioms Kasumi.Impact.Atlas.Rail.track_jac
#print axioms Kasumi.Impact.Atlas.Rail.branch_fderivative
#print axioms Kasumi.Impact.Atlas.Rail.track_fderivative
