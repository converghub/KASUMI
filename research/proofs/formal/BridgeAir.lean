import BridgeModel

/-! In each smooth gas branch the tangential velocity is transported at
the laboratory normal speed. Its transverse derivative in the third
coordinate contributes to the velocity gradient but not to the divergence. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock
attribute [local simp] last3

def waveRate (s : Stream) (V t : ℝ) (x : X) : Slot → ℝ
  | none => -(V+s.u) * (Real.cos (phase s V t x) / s.u)
  | some a => ![Real.cos (phase s V t x) / s.u,0,Real.cos (x 2)] a

theorem wave_line (s : Stream) (V t : ℝ) (x : X) (b : Slot) :
    HasDerivAt (fun y => (cut (air s V) t x b y).v 1) (waveRate s V t x b) (coord t x b) := by
  cases b with
  | none =>
    have h := ((((hasDerivAt_id' t).const_mul V).const_sub (x 0)).div_const s.u).sub
      (hasDerivAt_id' t)
    convert h.sin.add_const (Real.sin (x 2)) using 1
    unfold waveRate phase
    field_simp [s.right.ne']
    ring
  | some a =>
    have h (i : D) : HasDerivAt (fun y => Function.update x a y i)
        (if i=a then 1 else 0) (x a) := by
      by_cases hi : i=a
      · subst i
        simpa using hasDerivAt_id' (x a)
      simpa [Function.update_of_ne hi,hi] using hasDerivAt_const (x a) (x i)
    have hp := (((h 0).sub_const (V*t)).div_const s.u).sub_const t
    convert hp.sin.add (h 2).sin using 1
    simp only [Function.update_eq_self]
    fin_cases a <;> norm_num [waveRate,phase,Fin.ext_iff,Matrix.cons_val]
    ring

theorem wave_transport (s : Stream) (V t : ℝ) (x : X) :
    (∑ b, mass (axis b) (air s V t x) * waveRate s V t x b) = 0 := by
  have hu (a : D) : NormalTrace.u (axis (some a)).ν (air s V t x) = (air s V t x).v a := by
    simp [axis,NormalTrace.u,ite_mul]
  rw [Fintype.sum_option,Fin.sum_univ_three]
  simp only [mass,NormalTrace.j,hu]
  norm_num [axis,time,NormalTrace.u,air,waveRate]
  ring

def airRate (s : Stream) (V t : ℝ) (x : X) (b : Slot) : Rates D :=
  let r := mass (axis b) (air s V t x) * waveRate s V t x b
  ⟨0,fun a => tangent a * r,wave s V t x * r,fun a => tangent a * waveRate s V t x b⟩

theorem air_line (s : Stream) (V t : ℝ) (x : X) (b : Slot) :
    Along gas (axis b) (cut (air s V) t x b) (coord t x b) (airRate s V t x b) := by
  let q := cut (air s V) t x b
  let z := coord t x b
  have hq : q z = air s V t x := by cases b <;> simp [q,z,coord,cut]
  have hr : HasDerivAt (fun y => (q y).ρ) 0 z := by
    cases b <;> exact hasDerivAt_const _ _
  have hp : HasDerivAt (fun y => (q y).p) 0 z := by
    cases b <;> exact hasDerivAt_const _ _
  have hv (a : D) : HasDerivAt (fun y => (q y).v a) (tangent a * waveRate s V t x b) z := by
    fin_cases a
    · norm_num [tangent,Matrix.cons_val]
      cases b <;> exact hasDerivAt_const _ _
    · simpa [tangent] using wave_line s V t x b
    norm_num [tangent,Matrix.cons_val]
    cases b <;> exact hasDerivAt_const _ _
  have hn : HasDerivAt (fun y => NormalTrace.u (axis b).ν (q y)) 0 z := by
    convert HasDerivAt.sum (u:=Finset.univ) (fun i _ => (hv i).const_mul ((axis b).ν i)) using 1
    cases b with
    | none => simp [axis,time]
    | some i =>
      simp only [axis,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      fin_cases i <;> norm_num [tangent,waveRate,Matrix.cons_val]
  have hm : HasDerivAt (fun y => mass (axis b) (q y)) 0 z := by
    simpa only [zero_mul,mul_zero,add_zero] using hr.mul (hn.sub_const (axis b).D)
  refine ⟨hm,?_,?_,hv⟩
  · intro a
    convert (hm.mul (hv a)).add ((hp.sub_const gas.pInf).mul_const ((axis b).ν a)) using 1
    rw [hq]
    unfold airRate
    ring
  have hu := ((hp.div_const (gas.γ-1)).add_const gas.pInf).add (hr.mul_const gas.q)
  have hk := (hr.mul (HasDerivAt.sum (u:=Finset.univ) (fun i _ => (hv i).pow 2))).div_const 2
  convert ((hn.sub_const (axis b).D).mul (hu.add hk)).add
    ((hp.sub_const gas.pInf).mul hn) using 1
  rw [hq]
  norm_num [airRate,mass,NormalTrace.j,Fin.sum_univ_three,tangent,air]
  ring

theorem air_solves (s : Stream) (V t : ℝ) (x : X) :
    ∃ r, Single gas (air s V) t x 0 0 r := by
  refine ⟨airRate s V t x,air_line s V t x,?_,?_,?_,?_⟩
  · rintro (_|a) <;> exact ⟨differentiableAt_const _,differentiableAt_const _⟩
  · simp [airRate]
  · intro a
    simp only [airRate,←Finset.mul_sum,wave_transport,mul_zero,Pi.zero_apply]
  simp only [airRate,←Finset.mul_sum,wave_transport,mul_zero]

def spinZ (u : ℝ → X → NormalTrace.State D) (t : ℝ) (x : X) :=
  deriv (fun y => (u t (Function.update x 0 y)).v 1) (x 0) -
  deriv (fun y => (u t (Function.update x 1 y)).v 0) (x 1)

theorem spin_air (s : Stream) (V t : ℝ) (x : X) :
    spinZ (air s V) t x = Real.cos (phase s V t x) / s.u := by
  have h := (wave_line s V t x (some 0)).deriv
  simp only [cut,coord,waveRate,Matrix.cons_val_zero] at h
  rw [spinZ,h]
  simp [air]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.wave_line
#print axioms Kasumi.Bridge.wave_transport
#print axioms Kasumi.Bridge.air_line
#print axioms Kasumi.Bridge.air_solves
#print axioms Kasumi.Bridge.spin_air
