import ImpactSignals
import ImpactFanShear
import ImpactPanel

/-! A sheared rarefaction supplies its own apex extension. All spatial
fractions can be evaluated at the initial time even though the physical
fluid there has no unique limiting trace. -/
noncomputable section
namespace Kasumi.Impact.Fan
open Coupled Wedge Finset

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (x t : ℝ) {d : ℝ}

def raySpeed (d : ℝ) (z : X) := head a u + (tail a u d - head a u)*z 1

theorem ray_position (d : ℝ) (z : X) :
    chart (path x t (head a u)) (path x t (tail a u d)) z 1 =
      x + raySpeed a u d z * (z 0 - t) := by
  simp only [chart,width,path_pos,Matrix.cons_val_one,Matrix.cons_val_zero,raySpeed]
  ring

theorem ray_rate (d : ℝ) {z : X} (ht : t < z 0) :
    xi x t (chart (path x t (head a u)) (path x t (tail a u d)) z) = raySpeed a u d z :=
  xi_eq x t (z := chart (path x t (head a u)) (path x t (tail a u d)) z) ht (ray_position a u x t d z)

theorem ray_bound (hd : -a.P < d) (hn : d < 0) (z : X) (hz : z 1 ≤ 1) :
    0 < C a u (raySpeed a u d z) := by
  apply C_pos a u hd
  unfold raySpeed
  linarith only [mul_le_mul_of_nonneg_left hz (sub_pos.mpr (ordered a u hd hn).1).le]

def display (d : ℝ) : Body where
  ρ := fun z => rho a u (raySpeed a u d z)
  p := fun z => P a u (raySpeed a u d z) - a.g.pInf
  e := fun z => e a u (raySpeed a u d z)
  θ := fun z => P a u (raySpeed a u d z) /
    ((a.g.γ-1)*rho a u (raySpeed a u d z)) / a.g.cv
  v := fun z => axial (v a u (raySpeed a u d z))
    (f (-(z 0 - t) * rho a u (raySpeed a u d z) * C a u (raySpeed a u d z) / a.ρ))
  F := fun _ => eye
  μ := 0
  ζ := 0
  q := 0
  W := fun _ => 0
  P := fun _ _ _ => 0
  solid := false

theorem display_stress (d : ℝ) (z : X) (i j : Axis) :
    stress (display a u f t d) z i j =
      if i = j then -(display a u f t d).p z else 0 := by
  simp [display,stress,elastic]

theorem agrees (d : ℝ) {z : X} (ht : t < z 0) (j : Channel) (k : Slot) :
    j.flow (display a u f t d) k z =
      j.flow (Shear.body a u f x t) k (chart (path x t (head a u)) (path x t (tail a u d)) z) := by
  let B := Shear.body a u f x t
  let y := chart (path x t (head a u)) (path x t (tail a u d)) z
  have hs : stress (display a u f t d) z = stress B y := by
    funext i j
    rw [display_stress,Shear.stress_eq,stress_eq]
    simp only [display,body,y,ray_rate a u x t d ht]
  have h := ray_rate a u x t d ht
  cases j <;>
    simp only [Channel.flow,total,thermal,momentum,mass,traction,kinetic,hs] <;>
    simp only [Shear.body,body,display,Shear.label,h,Pi.zero_apply] <;> rfl

theorem display_smooth (hf : ContDiff ℝ 2 f) {z : X} (hc : 0 < C a u (raySpeed a u d z))
    (j : Channel) (k : Slot) : ContDiffAt ℝ 1 (j.flow (display a u f t d) k) z := by
  let B := display a u f t d
  have hξ : ContDiffAt ℝ 1 (raySpeed a u d) z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiff_apply ℝ ℝ (1:Slot)).contDiffAt)
  obtain ⟨hn,hr,hp,he,_⟩ := profile_smooth a u hc
  have hρ : ContDiffAt ℝ 1 B.ρ z := hr.comp z hξ
  have hE : ContDiffAt ℝ 1 B.e z := he.comp z hξ
  have hP : ContDiffAt ℝ 1 B.p z := (hp.comp z hξ).sub contDiffAt_const
  have hv (i : Axis) : ContDiffAt ℝ 1 (fun y => B.v y i) z := by
    fin_cases i
    · exact hn.comp z hξ
    · exact contDiffAt_const (c := (0:ℝ))
    have hC : ContDiffAt ℝ 1 (fun y => C a u (raySpeed a u d y)) z :=
      contDiffAt_const.sub (contDiffAt_const.mul (hξ.sub contDiffAt_const))
    have ht : ContDiffAt ℝ 1 (fun y : X => -(y 0-t)) z :=
      ((contDiff_apply ℝ ℝ (0 : Slot)).contDiffAt.sub contDiffAt_const).neg
    exact (hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt.comp z
      (((ht.mul hρ).mul hC).div_const a.ρ)
  have hm (s : Slot) : ContDiffAt ℝ 1 (mass B s) z := by
    cases s using Fin.cases with
    | zero => exact hρ.mul (contDiffAt_const (c := 1))
    | succ i => exact hρ.mul (hv i)
  have ht (i : Axis) (s : Slot) : ContDiffAt ℝ 1 (traction B i s) z := by
    cases s using Fin.cases with
    | zero => exact contDiffAt_const (c := (0:ℝ))
    | succ m =>
      have e' : traction B i m.succ = if i = m then -B.p else 0 := by
        funext w
        change stress (display a u f t d) w i m = _
        rw [display_stress]
        split <;> rfl
      rw [e']
      split
      · exact hP.neg
      exact contDiffAt_const (c := (0:ℝ))
  have hI (i : Axis) : ContDiffAt ℝ 1 (momentum B i k) z := ((hm k).mul (hv i)).sub (ht i k)
  have hU : ContDiffAt ℝ 1 (thermal B k) z := by
    refine ((hm k).mul hE).add ?_
    cases k using Fin.cases <;> exact contDiffAt_const (c := (0:ℝ))
  cases j with
  | density => exact hm k
  | impulse i => exact hI i
  | caloric => exact hU
  | energy =>
    have hK : ContDiffAt ℝ 1 (kinetic B) z :=
      (ContDiffAt.sum (s := univ) fun i _ => (hv i).pow 2).div_const _
    exact (hU.add ((hm k).mul ((contDiffAt_const (c := (0:ℝ))).sub hK))).add
      (ContDiffAt.sum (s := univ) fun i _ => (hI i).mul (hv i))

theorem panel (hf : ContDiff ℝ 2 f) (hd : -a.P < d) (hn : d < 0)
    {v w : ℝ} (hv : t ≤ v) :
    Panel v w (path x t (head a u)) (path x t (tail a u d)) (Shear.body a u f x t) := by
  let l := path x t (head a u)
  let r := path x t (tail a u d)
  have hint (z : X) (hz : z ∈ reference v w) (h : v < z 0) :
      Interior (Shear.body a u f x t) (chart l r z) := by
    have ht := hv.trans_lt h
    have hc : 0 < C a u (xi x t (chart l r z)) := by
      rw [ray_rate a u x t d ht]
      exact ray_bound a u hd hn z ((reference_iff z).mp hz).2.1.2
    exact ⟨Shear.equations a u f hf x t ht hc,by simp [viscosity,diss,Shear.body,body]⟩
  refine ⟨fun y hy => ?_,hint,fun j => ⟨j.flow (display a u f t d),?_,?_,?_,?_⟩⟩
  · rw [path_pos,path_pos]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (ordered a u hd hn).1.le
      (sub_nonneg.mpr (hv.trans hy.1))) x
  · intro k z hz
    exact display_smooth a u f t hf (ray_bound a u hd hn z ((reference_iff z).mp hz).2.1.2) j k
  · exact fun k z hp => agrees a u f x t d (hv.trans_lt hp) j k
  · exact fun k z hz hp => (hint z hz hp).differentiable j k
  · rcases hv.eq_or_lt with he|hl
    · left
      simp [width,path_pos,he]
    right
    exact fun k z hz => agrees a u f x t d (hz.symm ▸ hl : t < z 0) j k

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.ray_position
#print axioms Kasumi.Impact.Fan.ray_rate
#print axioms Kasumi.Impact.Fan.ray_bound
#print axioms Kasumi.Impact.Fan.display_stress
#print axioms Kasumi.Impact.Fan.agrees
#print axioms Kasumi.Impact.Fan.display_smooth
#print axioms Kasumi.Impact.Fan.panel
