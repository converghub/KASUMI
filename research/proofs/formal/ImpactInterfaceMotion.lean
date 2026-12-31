import ImpactInterfacePulse

/-! A single continuous material motion for the whole shock family.
The explicit inverse rules out interpenetration. Directional derivatives
away from the front give the velocity and all nine deformation entries of
the same two fields used in the conservation and caloric theorems. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled PhaseAffine Finset Filter
open scoped Topology

def materialLevel (A : Crystal) (ν : Vec) (d t : ℝ) (Y : Vec) :=
  dot ν Y + impedance A d * t

def spatialLevel (A : Crystal) (ν v : Vec) (d t : ℝ) (y : Vec) :=
  dot ν y - speed A ν v d * t

def motion (A : Crystal) (ν v : Vec) (d t : ℝ) (Y : Vec) : Vec := fun i =>
  Y i + t*v i - d * max (materialLevel A ν d t Y) 0 * ν i

def label (A : Crystal) (ν v : Vec) (d t : ℝ) (y : Vec) : Vec := fun i =>
  y i - t*v i + d / (1-d) * max (spatialLevel A ν v d t y) 0 * ν i

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ} (t : ℝ)

theorem motion_continuous (ν : Vec) (d : ℝ) :
    Continuous (fun z : ℝ × Vec => motion A ν v d z.1 z.2) := by
  apply continuous_pi
  intro i
  unfold motion materialLevel dot
  fun_prop

theorem label_continuous (ν : Vec) (d : ℝ) :
    Continuous (fun z : ℝ × Vec => label A ν v d z.1 z.2) := by
  apply continuous_pi
  intro i
  unfold label spatialLevel dot
  fun_prop

theorem motion_level (hn : dot ν ν = 1) (d : ℝ) (Y : Vec) :
    spatialLevel A ν v d t (motion A ν v d t Y) =
      materialLevel A ν d t Y - d * max (materialLevel A ν d t Y) 0 := by
  let a := d * max (materialLevel A ν d t Y) 0
  have he : dot ν (motion A ν v d t Y) = dot ν Y + t * dot ν v - a * dot ν ν := by
    simp only [dot,motion,a,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum,
      mul_left_comm (ν _) t,mul_left_comm (ν _) (d * _)]
  rw [spatialLevel,he,hn,speed]
  unfold a materialLevel
  ring

theorem label_level (hn : dot ν ν = 1) (d : ℝ) (y : Vec) :
    materialLevel A ν d t (label A ν v d t y) =
      spatialLevel A ν v d t y + d / (1-d) * max (spatialLevel A ν v d t y) 0 := by
  let a := d / (1-d) * max (spatialLevel A ν v d t y) 0
  have he : dot ν (label A ν v d t y) = dot ν y - t * dot ν v + a * dot ν ν := by
    simp only [dot,label,a,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum,
      mul_left_comm (ν _) t,mul_left_comm (ν _) (d / (1-d) * _)]
  rw [materialLevel,he,hn]
  unfold a spatialLevel speed
  ring

theorem front_side (hn : dot ν ν = 1) (hu : d < 1) (Y : Vec) :
    (spatialLevel A ν v d t (motion A ν v d t Y) ≤ 0 ↔ materialLevel A ν d t Y ≤ 0) ∧
    (spatialLevel A ν v d t (motion A ν v d t Y) = 0 ↔ materialLevel A ν d t Y = 0) := by
  rw [motion_level A v t hn]
  rcases le_or_gt (materialLevel A ν d t Y) 0 with h|h
  · simp [max_eq_right h]
  have hp : 0 < materialLevel A ν d t Y - d * materialLevel A ν d t Y := by
    linarith only [mul_pos (sub_pos.mpr hu) h]
  rw [max_eq_left h.le]
  exact ⟨iff_of_false (not_le.mpr hp) (not_le.mpr h),iff_of_false hp.ne' h.ne'⟩

theorem shock_bijection (hn : dot ν ν = 1) (hu : d < 1) :
    Function.LeftInverse (label A ν v d t) (motion A ν v d t) ∧
    Function.RightInverse (label A ν v d t) (motion A ν v d t) := by
  have hp := sub_pos.mpr hu
  constructor
  · intro Y
    have hx : ∀ s : ℝ, d / (1-d) * max (s - d * max s 0) 0 = d * max s 0 := by
      intro s
      rcases le_or_gt s 0 with h|h
      · simp [max_eq_right h]
      rw [max_eq_left h.le,max_eq_left (by linarith only [mul_pos hp h])]
      field_simp
      ring
    funext i
    rw [label,motion_level A v t hn,hx,motion]
    ring
  intro y
  have hx : ∀ s : ℝ, d * max (s + d / (1-d) * max s 0) 0 = d / (1-d) * max s 0 := by
    intro s
    rcases le_or_gt s 0 with h|h
    · simp [max_eq_right h]
    rw [max_eq_left h.le,show s + d/(1-d)*s = s/(1-d) by field_simp; ring,
      max_eq_left (div_pos h hp).le]
    ring
  funext i
  rw [motion,label_level A v t hn,hx,label]
  ring

def materialState (A : Crystal) (ν v : Vec) (d t : ℝ) (Y : Vec) :=
  if materialLevel A ν d t Y ≤ 0 then crystal A ν v 0 else crystal A ν v d

theorem material_state (hn : dot ν ν = 1) (hu : d < 1) (Y : Vec) :
    materialState A ν v d t Y =
      if spatialLevel A ν v d t (motion A ν v d t Y) ≤ 0 then
        crystal A ν v 0 else crystal A ν v d := by
  simp only [materialState,(front_side A v t hn hu Y).1]

theorem motion_rate (Y : Vec) (h : materialLevel A ν d t Y ≠ 0) (u : ℝ) (w : Vec)
    (x : X) (i : Axis) :
    let B := materialState A ν v d t Y
    HasDerivAt (fun s => motion A ν v d (t+s*u) (Y+s • w) i)
      (u * B.v x i + dot (B.F x i) w) 0 := by
  let f : ℝ → ℝ := fun s => materialLevel A ν d (t+s*u) (Y+s • w)
  have hf : HasDerivAt f (dot ν w + impedance A d * u) 0 := by
    have hw (j : Axis) := ((((hasDerivAt_id' (0:ℝ)).mul_const (w j)).const_add
      (Y j)).const_mul (ν j))
    have ht := (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add t).const_mul (impedance A d)
    simpa only [f,materialLevel,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
      using (HasDerivAt.sum (u:=univ) fun j _ => hw j).add ht
  have hz : f 0 = materialLevel A ν d t Y := by simp [f]
  have hy := (((hasDerivAt_id' (0:ℝ)).mul_const (w i)).const_add (Y i)).add
    ((((hasDerivAt_id' (0:ℝ)).mul_const u).const_add t).mul_const (v i))
  dsimp only [materialState]
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [if_pos h'.le]
    have hm : HasDerivAt (fun s => max (f s) 0) 0 0 := by
      apply (hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds (hz.trans_lt h'))] with s hs
      exact max_eq_right (le_of_lt hs)
    apply (hy.sub ((hm.const_mul d).mul_const (ν i))).congr_deriv
    simp [crystal,homogeneous,squeeze,dot,eye,ite_mul]
    ring
  rw [if_neg (not_le.mpr h')]
  have hm : HasDerivAt (fun s => max (f s) 0) (dot ν w + impedance A d*u) 0 := by
    apply hf.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds (h'.trans_eq hz.symm))] with s hs
    exact max_eq_left (le_of_lt hs)
  apply (hy.sub ((hm.const_mul d).mul_const (ν i))).congr_deriv
  have ht : dot (squeeze ν d i) w = w i - d * ν i * dot ν w := by
    simp only [squeeze,tensor,dot,sub_mul,sum_sub_distrib,eye,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,if_true,mul_assoc,←mul_sum]
  rw [show (crystal A ν v d).F x = squeeze ν d from rfl,ht]
  simp only [crystal,homogeneous]
  ring

theorem motion_velocity (Y : Vec) (h : materialLevel A ν d t Y ≠ 0) (x : X) (i : Axis) :
    HasDerivAt (fun s => motion A ν v d (t+s) Y i)
      ((materialState A ν v d t Y).v x i) 0 := by
  simpa [dot] using motion_rate A v t Y h 1 0 x i

theorem motion_deformation (Y : Vec) (h : materialLevel A ν d t Y ≠ 0) (x : X) (i j : Axis) :
    HasDerivAt (fun s : ℝ => motion A ν v d t (Y + s • (Pi.single j 1 : Vec)) i)
      ((materialState A ν v d t Y).F x i j) 0 := by
  simpa [dot,Pi.single_apply,mul_ite] using motion_rate A v t Y h 0 (Pi.single j 1) x i

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.motion_continuous
#print axioms Kasumi.Impact.Interface.label_continuous
#print axioms Kasumi.Impact.Interface.motion_level
#print axioms Kasumi.Impact.Interface.label_level
#print axioms Kasumi.Impact.Interface.front_side
#print axioms Kasumi.Impact.Interface.shock_bijection
#print axioms Kasumi.Impact.Interface.material_state
#print axioms Kasumi.Impact.Interface.motion_rate
#print axioms Kasumi.Impact.Interface.motion_velocity
#print axioms Kasumi.Impact.Interface.motion_deformation
