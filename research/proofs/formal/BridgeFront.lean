import BridgeBulk

/-! The chart flux is exactly the physical flux through a moving plane.
Only the gas entropy equation acquires a positive singular source. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock NormalTrace

def moving (V : ℝ) (i : D) (q : Q) : Component → ℝ
  | .mass => j normal V (q i)
  | .momentum a => j normal V (q i)*(q i).v a + FrontHeat.p (material i) (q i)*normal a
  | .energy => (u normal (q i)-V)*FrontHeat.E (material i) (q i) +
      FrontHeat.p (material i) (q i) * u normal (q i)
  | .entropy => FrontHeat.entropyFlux (material i) normal V (q i)

theorem chart_flux (V : ℝ) (i : D) (m : Component) (w : Field) (p : Point) :
    transport V i m w timeX p = moving V i (w p.1.1 (point V p)) m := by
  have hn : (axis timeX).ν = normal := by funext a; fin_cases a <;> rfl
  have hz : (axis timeX).D = 0 := rfl
  have ht (a : State D) : NormalTrace.u (0 : X) a = 0 := by
    simp [axis,time,NormalTrace.u]
  have hs (a : State D) : StiffPhase.s (material i) (localState 0 a) =
      StiffPhase.s (material i) (localState normal a) := rfl
  cases m <;>
    simp only [transport,current,moving,if_true,ContinuumEntropy.trace,FrontHeat.entropyFlux,
      mass,mom,total,j,hn,hz,ht,hs,show (axis none).D = -1 from rfl,
      show (axis none).ν = 0 from rfl,Pi.zero_apply] <;>
    ring

variable {N : ℝ} (hN : 1 < N) (V : ℝ)

def left (c : ℝ) := layer (up N hN) V (scale hN) (slip c)
def right (c : ℝ) := layer (down N hN) V (scale hN) (slip c)
def entropyJump (t : ℝ) (x : X) :=
  FrontHeat.entropyFlux gas normal V (air (down N hN) V t x) -
  FrontHeat.entropyFlux gas normal V (air (up N hN) V t x)

def jumpTerm (i : D) (m : Component) (p : Point) :=
  match m with
  | .entropy => if i=0 then entropyJump hN V p.1.1 (point V p) else 0
  | _ => 0

theorem contact (c t : ℝ) (x : X) (hx : x 0 = V*t) (i : D) :
    FrontHeat.Admissible (material i) normal V (left hN V c t x i) (right hN V c t x i) := by
  by_cases h : i=0
  · subst i
    exact (jump hN V t x hx).1
  have he : left hN V c t x i = right hN V c t x i := by
    fin_cases i
    · exact False.elim (h rfl)
    · rfl
    rfl
  rw [he]
  exact ⟨⟨rfl,fun _ => rfl,rfl⟩,by norm_num [normal,Fin.sum_univ_three,last3],
    Or.inr ⟨rfl,Or.inl rfl⟩⟩

theorem moving_jump (c : ℝ) (i : D) (m : Component) (p : Point) (hp : p.1.2 = 0) :
    transport V i m (right hN V c) timeX p -
      transport V i m (left hN V c) timeX p = jumpTerm hN V i m p := by
  rw [chart_flux,chart_flux]
  have hx : point V p 0 = V * p.1.1 := by simp [point,hp]
  have h := (contact hN V c _ _ hx i).1
  cases m with
  | mass => exact sub_eq_zero.mpr h.mass.symm
  | momentum a => exact sub_eq_zero.mpr (h.momentum a).symm
  | energy => exact sub_eq_zero.mpr h.energyFlux.symm
  | entropy =>
    fin_cases i
    · rfl
    · exact sub_eq_zero.mpr rfl
    exact sub_eq_zero.mpr rfl

theorem jump_sign (i : D) (m : Component) (p : Point) (hp : p.1.2 = 0) :
    0 ≤ jumpTerm hN V i m p := by
  cases m <;> try exact le_rfl
  simp only [jumpTerm]
  split
  · exact (jump hN V _ (point V p) (by simp [point,hp])).2.2.le
  exact le_rfl

theorem amplification (t : ℝ) (x : X) (hx : x 0 = V*t) :
    spinZ (air (down N hN) V) t x =
      ((up N hN).u / (down N hN).u) * spinZ (air (up N hN) V) t x ∧
    1 < (up N hN).u / (down N hN).u := by
  constructor
  · rw [spin_air,spin_air]
    simp only [phase,hx,sub_self,zero_div]
    have h := (up N hN).right
    have k := (down N hN).right
    field_simp
    ring
  exact (one_lt_div (down N hN).right).mpr (speed_drop hN)

theorem observed_amplification :
    0 < spinZ (air (up N hN) V) 0 0 ∧
    spinZ (air (up N hN) V) 0 0 < spinZ (air (down N hN) V) 0 0 := by
  have hu : 0 < spinZ (air (up N hN) V) 0 0 := by
    rw [spin_air]
    simpa [phase] using (one_div_pos.mpr (up N hN).right)
  obtain ⟨he,hi⟩ := amplification hN V 0 0 (by simp)
  rw [he]
  exact ⟨hu,lt_mul_of_one_lt_left hu hi⟩

end Kasumi.Bridge
#print axioms Kasumi.Bridge.chart_flux
#print axioms Kasumi.Bridge.contact
#print axioms Kasumi.Bridge.moving_jump
#print axioms Kasumi.Bridge.jump_sign
#print axioms Kasumi.Bridge.amplification
#print axioms Kasumi.Bridge.observed_amplification
