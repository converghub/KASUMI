import ContinuumModel

/-! Exact conservative derivatives. Both the pressure in the stress and
the pressure work in the energy current use the mechanical pressure. -/
noncomputable section
namespace Kasumi.Continuum
open Finset EulerRay NormalTrace StiffPhase

def densityE (e : EOS) (i : D) (T s : ℝ) :=
  massOf i*keep T + e.pInf + massOf i*e.q + massOf i*s^2/2

theorem energy_eq {n : X} (hn : unit n) (e : EOS) (i : D) (T s : ℝ) :
    FrontHeat.E e (state e i n T s) = densityE e i T s := by
  have hg := sub_pos.mpr e.exponent
  simp only [FrontHeat.E,FrontHeat.U,state,densityE,norm_sq hn]
  field_simp
  ring

def temporalRate (i : D) (n : X) (s dT ds : ℝ) : Rates D :=
  ⟨0,fun a => massOf i * (n a*ds),massOf i*(dT+s*ds),fun a => n a*ds⟩

def spaceRate (e : EOS) (i : D) (n : X) (T s : ℝ) (b : D) (ds : ℝ) : Rates D :=
  ⟨massOf i*(n b*ds),fun a => (2*massOf i*n a*s)*(n b*ds),
    (densityE e i T s+FrontHeat.p e (state e i n T s)+massOf i*s^2)*(n b*ds),
    fun a => n a*ds⟩

theorem time_line {n : X} (hn : unit n) (e : EOS) (i : D)
    {T s : ℝ → ℝ} {dT ds t : ℝ} (hT : HasDerivAt T dT t)
    (hs : HasDerivAt s ds t) (hp : 0 < T t) :
    Along e (axis none) (fun a => state e i n (T a) (s a)) t
      (temporalRate i n (s t) dT ds) := by
  refine ⟨?_,?_,?_,fun a => hs.const_mul (n a)⟩
  · simpa [axis,time,mass,j,NormalTrace.u,state,temporalRate] using
      hasDerivAt_const t (massOf i)
  · intro a
    simpa [axis,time,mass,j,mom,NormalTrace.u,state,temporalRate] using
      ((hs.const_mul (n a)).const_mul (massOf i))
  simp only [axis,time,total,NormalTrace.u,Pi.zero_apply,zero_mul,sum_const_zero,
    sub_neg_eq_add,zero_add,one_mul,mul_zero,add_zero,energy_eq hn,temporalRate]
  have h := (((((keep_rate hT hp).const_mul (massOf i)).add_const e.pInf).add_const
    (massOf i*e.q)).add (((hs.pow 2).const_mul (massOf i)).div_const 2))
  convert h using 1
  norm_num
  ring

theorem space_line {n : X} (hn : unit n) (e : EOS) (i b : D) (T : ℝ)
    {s : ℝ → ℝ} {ds t : ℝ} (hs : HasDerivAt s ds t) :
    Along e (axis (some b)) (fun a => state e i n T (s a)) t
      (spaceRate e i n T (s t) b ds) := by
  have hu (r : ℝ) : NormalTrace.u (axis (some b)).ν (state e i n T r) = n b*r := by
    simp [NormalTrace.u,axis,state,ite_mul]
  have hm (r : ℝ) : mass (axis (some b)) (state e i n T r) = massOf i * (n b*r) := by
    rw [mass,j,hu]
    simp [axis,state]
  have hq := (hs.const_mul (n b)).const_mul (massOf i)
  refine ⟨?_,?_,?_,fun a => hs.const_mul (n a)⟩
  · simp only [hm]; exact hq
  · intro a
    simp only [mom,hm,spaceRate]
    convert (hq.mul (hs.const_mul (n a))).add_const
      (FrontHeat.p e (state e i n T (s t))*(axis (some b)).ν a) using 1
    ring
  have hE := (((hs.pow 2).const_mul (massOf i)).div_const 2).const_add
    (massOf i*keep T + e.pInf + massOf i*e.q)
  have hf := ((hs.const_mul (n b)).mul hE).add
    ((hs.const_mul (n b)).const_mul (FrontHeat.p e (state e i n T (s t))))
  simp only [total,hu,energy_eq hn,spaceRate,show (axis (some b)).D = 0 from rfl,sub_zero]
  convert hf using 1
  unfold densityE
  norm_num
  ring

end Kasumi.Continuum
#print axioms Kasumi.Continuum.energy_eq
#print axioms Kasumi.Continuum.time_line
#print axioms Kasumi.Continuum.space_line
