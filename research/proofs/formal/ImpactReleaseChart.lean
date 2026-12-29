import ImpactRelease

/-! A regular chart for all currents including the transverse heat
flux in the rarefaction. The current at the physical vertex need
not have a unique limit. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge Finset

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {q : ℝ}

def model (s : Scalar) : Body where
  ρ := fun z => Fan.rho a u (s z)
  p := fun z => Fan.P a u (s z) - a.g.pInf
  e := fun z => Fan.e a u (s z)
  v := fun z => axial (Fan.v a u (s z)) (lateral d b i z)
  q := fun z => ![0,Fan.rho a u (s z) * (drift d (z 0)^2 * y b z),0]
  W := fun _ => 0
  P := fun _ _ _ => 0
  μ := 0
  ζ := 0
  θ := 0
  F := fun _ => eye
  solid := false

theorem model_stress (s : Scalar) (z : X) (j l : Axis) :
    stress (model d a u b i s) z j l =
      if j = l then -(model d a u b i s).p z else 0 := by
  simp [stress,model,elastic]

theorem model_agrees {z r : X} (s : Scalar) (ht : z 0 = r 0)
    (hy : z 2 = r 2) (h : s z = Fan.xi x t r) (j : Channel) (k : Slot) :
    j.flow (model d a u b i s) k z = j.flow (branch d a u x t b i) k r := by
  have hs : stress (model d a u b i s) z = stress (branch d a u x t b i) r := by
    funext n m
    rw [model_stress,pressure]
    simp only [model,h]
  cases j <;>
    simp only [Channel.flow,total,thermal,momentum,mass,traction,kinetic,hs] <;>
    simp only [model,branch,Fan.body,lateral,y,ht,hy,h]

theorem model_smooth {s : Scalar} {z : X} (h : ContDiffAt ℝ 1 s z)
    (hc : 0 < Fan.C a u (s z)) (j : Channel) (k : Slot) :
    ContDiffAt ℝ 1 (j.flow (model d a u b i s) k) z := by
  let B := model d a u b i s
  obtain ⟨hn,hr,hp,he,_⟩ := Fan.profile_smooth a u hc
  have hρ : ContDiffAt ℝ 1 B.ρ z := hr.comp z h
  have hE : ContDiffAt ℝ 1 B.e z := he.comp z h
  have hP : ContDiffAt ℝ 1 B.p z := (hp.comp z h).sub contDiffAt_const
  have hv (n : Axis) : ContDiffAt ℝ 1 (fun y => B.v y n) z := by
    fin_cases n
    · exact hn.comp z h
    · exact contDiffAt_const (c := (0:ℝ))
    exact (lateral_smooth d b i).contDiffAt
  have hm (v : Slot) : ContDiffAt ℝ 1 (mass B v) z := by
    cases v using Fin.cases with
    | zero => exact hρ.mul (contDiffAt_const (c := 1))
    | succ n => exact hρ.mul (hv n)
  have ht (n : Axis) (v : Slot) : ContDiffAt ℝ 1 (traction B n v) z := by
    cases v using Fin.cases with
    | zero => exact contDiffAt_const (c := (0:ℝ))
    | succ m =>
      have eqn : traction B n m.succ = if n = m then -B.p else 0 := by
        funext r
        change stress (model d a u b i s) r n m = _
        rw [model_stress]
        split <;> rfl
      rw [eqn]
      split
      · exact hP.neg
      exact contDiffAt_const (c := (0:ℝ))
  have hI (n : Axis) : ContDiffAt ℝ 1 (momentum B n k) z := ((hm k).mul (hv n)).sub (ht n k)
  have hU : ContDiffAt ℝ 1 (thermal B k) z := by
    refine ((hm k).mul hE).add ?_
    fin_cases k
    · exact contDiffAt_const (c := (0:ℝ))
    · exact contDiffAt_const (c := (0:ℝ))
    · exact hρ.mul (((drift_smooth d).contDiffAt.pow 2).mul (y_smooth b).contDiffAt)
    exact contDiffAt_const (c := (0:ℝ))
  cases j with
  | density => exact hm k
  | impulse n => exact hI n
  | caloric => exact hU
  | energy =>
    have hK : ContDiffAt ℝ 1 (kinetic B) z :=
      (ContDiffAt.sum (s := univ) fun n _ => (hv n).pow 2).div_const _
    exact (hU.add ((hm k).mul ((contDiffAt_const (c := (0:ℝ))).sub hK))).add
      (ContDiffAt.sum (s := univ) fun n _ => (hI n).mul (hv n))

theorem regular {e : ℝ} (hq : -a.P < q) (hn : q < 0) (j : Channel) :
    Apex.Regular t e (left a u x t) (right a u x t q) (j.flow (branch d a u x t b i))
      (j.flow (model d a u b i (Fan.raySpeed a u q))) := by
  refine ⟨?_,?_,?_,Or.inl ?_⟩
  · intro k z hz
    exact model_smooth d a u b i (s := Fan.raySpeed a u q)
      (contDiffAt_const.add (contDiffAt_const.mul (contDiff_apply ℝ ℝ (1:Slot)).contDiffAt))
      (Fan.ray_bound a u hq hn z ((reference_iff z).mp hz).2.1.2) j k
  · intro k z ht
    exact model_agrees d a u x t b i (z := z)
      (r := chart (left a u x t) (right a u x t q) z)
      (Fan.raySpeed a u q) rfl rfl (Fan.ray_rate a u x t q ht).symm j k
  · intro k z hz ht
    let p := chart (left a u x t) (right a u x t q) z
    have h : 0 < Fan.C a u (Fan.xi x t p) := by
      rw [show Fan.xi x t p = _ from Fan.ray_rate a u x t q ht]
      exact Fan.ray_bound a u hq hn z ((reference_iff z).mp hz).2.1.2
    have eqn : j.flow (branch d a u x t b i) k = j.flow (model d a u b i (Fan.xi x t)) k :=
      funext fun w => (model_agrees d a u x t b i _ (z := w) rfl rfl rfl j k).symm
    rw [eqn]
    exact (model_smooth d a u b i (Fan.xi_smooth x t (z := p) ht) h j k).differentiableAt le_rfl
  simp [width,left,right,path_start]

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.model_stress
#print axioms Kasumi.Impact.Film.Release.model_agrees
#print axioms Kasumi.Impact.Film.Release.model_smooth
#print axioms Kasumi.Impact.Film.Release.regular
