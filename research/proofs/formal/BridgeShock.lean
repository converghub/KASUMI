import BridgeModel

/-! The upstream sound speed is one. The front speed sets the laboratory
Mach at the origin independently of the incoming relative Mach. The
tangential shear has a common trace over the whole moving plane. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay

def up (N : ℝ) (hN : 1 < N) : Stream :=
  ⟨2,1,N,by norm_num,one_pos,zero_lt_one.trans hN⟩

theorem downstream_bounds {N : ℝ} (hN : 1 < N) :
    0 < (N^2+2)/(3*N) ∧ (N^2+2)/(3*N) < N := by
  have hn := zero_lt_one.trans hN
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [sq_nonneg (N-1)]

def down (N : ℝ) (hN : 1 < N) : Stream :=
  let u : ℝ := (N^2+2)/(3*N)
  have hn := zero_lt_one.trans hN
  have hu : 0 < u := (downstream_bounds hN).1
  have hd : 0 < N-u := sub_pos.mpr (downstream_bounds hN).2
  ⟨2*N/u,1+2*N*(N-u),u,by positivity,by positivity,hu⟩

theorem speed_drop {N : ℝ} (hN : 1 < N) :
    (down N hN).u < (up N hN).u :=
  (downstream_bounds hN).2

/-- The loss of normal kinetic energy supplies the enthalpy increase. -/
theorem temp_rise {N : ℝ} (hN : 1 < N) :
    (down N hN).T = 1/2 + (N^2 - (down N hN).u^2)/4 := by
  have hn := zero_lt_one.trans hN
  dsimp only [Stream.T,down]
  field_simp
  ring

theorem temp_order {N : ℝ} (hN : 1 < N) :
    (up N hN).T = 1/2 ∧ 1/2 < (down N hN).T := by
  refine ⟨rfl,?_⟩
  rw [temp_rise hN]
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr
    (pow_lt_pow_left₀ (speed_drop hN) (down N hN).right.le (by norm_num : (2:ℕ) ≠ 0)))
    (by norm_num))

theorem temp_upper {N : ℝ} (hN : 1 < N) :
    (down N hN).T < 1/2 + N^2/4 := by
  rw [temp_rise hN]
  linarith only [pow_pos (down N hN).right 2]

theorem air_rh {N : ℝ} (hN : 1 < N) (V t : ℝ) (x : X) (hx : x 0 = V*t) :
    FrontHeat.RH gas normal V (air (up N hN) V t x) (air (down N hN) V t x) := by
  let w := Real.sin (-t) + Real.sin (x 2)
  have ht (s : Stream) : wave s V t x = w := by simp [wave,phase,hx,w]
  have hu (s : Stream) : NormalTrace.u normal (air s V t x) = V+s.u := by
    simp [NormalTrace.u,Fin.sum_univ_three,normal,air,last3]
  have hj (s : Stream) : NormalTrace.j normal V (air s V t x) = s.ρ*s.u := by
    rw [NormalTrace.j,hu,add_sub_cancel_left]
    rfl
  have ha : (up N hN).ρ*(up N hN).u = 2*N := rfl
  have hb : (down N hN).ρ*(down N hN).u = 2*N :=
    div_mul_cancel₀ _ (down N hN).right.ne'
  have hp : (down N hN).P = 1+2*N*(N-(down N hN).u) := rfl
  have haP : (up N hN).P = 1 := rfl
  have hau : (up N hN).u = N := rfl
  have he : 3*N*(down N hN).u = N^2+2 :=
    mul_div_cancel₀ _ (by have := zero_lt_one.trans hN; positivity)
  rw [FrontHeat.equivalent]
  refine ⟨by rw [hj,hj,ha,hb],fun i => ?_,?_⟩
  · rw [hj,hj,ha,hb]
    fin_cases i <;> simp [air,normal,ht,hp,haP,hau,last3]
    ring
  have energy (s : Stream) :
      (NormalTrace.u normal (air s V t x)-V)*NormalTrace.energy gas.γ (air s V t x) +
        (air s V t x).p*NormalTrace.u normal (air s V t x) =
      s.ρ*s.u*((V+s.u)^2+w^2)/2+s.P*(V+2*s.u) := by
    rw [hu]
    norm_num [NormalTrace.energy,gas,air,Fin.sum_univ_three,last3,ht]
    ring
  rw [energy,energy,ha,hb,hp,haP,hau]
  apply sub_eq_zero.mp
  calc
    _ = (N-(down N hN).u)*(N^2+2-3*N*(down N hN).u) := by ring
    _ = 0 := by rw [he,sub_self,mul_zero]

theorem jump {N : ℝ} (hN : 1 < N) (V t : ℝ) (x : X) (hx : x 0 = V*t) :
    FrontHeat.Admissible gas normal V (air (up N hN) V t x) (air (down N hN) V t x) ∧
    0 < FrontHeat.shock gas normal V (air (up N hN) V t x) (air (down N hN) V t x) ∧
    0 < FrontHeat.entropyFlux gas normal V (air (down N hN) V t x) -
      FrontHeat.entropyFlux gas normal V (air (up N hN) V t x) := by
  have hn := zero_lt_one.trans hN
  have hp : (air (up N hN) V t x).p < (air (down N hN) V t x).p := by
    change 1 < 1+2*N*(N-(down N hN).u)
    exact lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr (speed_drop hN)))
  have hj : 0 < NormalTrace.j normal V (air (up N hN) V t x) := by
    simp [NormalTrace.j,NormalTrace.u,Fin.sum_univ_three,normal,air,up,last3,hn]
  have h : FrontHeat.Admissible gas normal V (air (up N hN) V t x) (air (down N hN) V t x) :=
    ⟨air_rh hN V t x hx,by norm_num [normal,Fin.sum_univ_three,last3],Or.inl ⟨hp,hj⟩⟩
  exact ⟨h,(FrontHeat.strict_iff h).1.mpr hp,(FrontHeat.strict_iff h).2.mpr hp⟩

theorem incoming {M N : ℝ} (hM : 0 ≤ M) (hN : 1 < N) :
    let a := air (up N hN) (M-N) 0 0
    Real.sqrt ((∑ i, a.v i ^ 2)*a.ρ/(gas.γ*a.p)) = M ∧
      Real.sqrt ((a.v 0-(M-N))^2*a.ρ/(gas.γ*a.p)) = N := by
  have hn := (zero_lt_one.trans hN).le
  norm_num [air,up,gas,Fin.sum_univ_three,last3,wave,phase,Real.sqrt_sq hM,Real.sqrt_sq hn]

theorem mach_two :
    let s := down 2 (by norm_num)
    s.u = 1 ∧ s.ρ = 4 ∧ s.P = 5 ∧ s.T = 5/4 := by
  norm_num [down,Stream.T]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.downstream_bounds
#print axioms Kasumi.Bridge.speed_drop
#print axioms Kasumi.Bridge.temp_rise
#print axioms Kasumi.Bridge.temp_order
#print axioms Kasumi.Bridge.temp_upper
#print axioms Kasumi.Bridge.air_rh
#print axioms Kasumi.Bridge.jump
#print axioms Kasumi.Bridge.incoming
#print axioms Kasumi.Bridge.mach_two
