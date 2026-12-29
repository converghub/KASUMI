import BridgeChart

/-! In the moving chart, the gas carries each conserved density at
relative normal speed u. Pressure work still uses laboratory velocity.
The time and normal rates cancel, even for the kinetic energy of the shear. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock
attribute [local simp] last3

def chartWave (s : Stream) (p : Point) :=
  Real.sin (p.1.2 / s.u - p.1.1) + Real.sin p.2.2

def airContent (s : Stream) (V : ℝ) (m : Component) (w : ℝ) :=
  match m with
  | .mass => s.ρ
  | .momentum a => s.ρ * ![V+s.u,w,0] a
  | .energy => s.P + s.ρ * ((V+s.u)^2 + w^2) / 2
  | .entropy => s.ρ * (Real.log s.P - 2 * Real.log s.ρ)

def airSlope (s : Stream) (m : Component) (w : ℝ) :=
  match m with
  | .momentum a => s.ρ * tangent a
  | .energy => s.ρ * w
  | _ => 0

theorem air_content_rate (s : Stream) (V : ℝ) (m : Component) (w : ℝ) :
    HasDerivAt (airContent s V m) (airSlope s m w) w := by
  cases m with
  | mass | entropy => exact hasDerivAt_const _ _
  | momentum a =>
    fin_cases a
    · change HasDerivAt (fun _ => s.ρ * (V+s.u)) (s.ρ * 0) w
      rw [mul_zero]
      exact hasDerivAt_const _ _
    · exact (hasDerivAt_id' w).const_mul s.ρ
    change HasDerivAt (fun _ => s.ρ * (0:ℝ)) (s.ρ * 0) w
    rw [mul_zero]
    exact hasDerivAt_const _ _
  | energy =>
    convert (((((hasDerivAt_id' w).pow 2).const_add ((V+s.u)^2)).const_mul s.ρ).div_const
      2).const_add s.P using 1
    norm_num [airSlope]
    ring

def airPressure (s : Stream) (m : Component) (a : D) (v : ℝ) :=
  match m with
  | .momentum i => s.P * (if i = a then 1 else 0)
  | .energy => s.P * v
  | _ => 0

def airChartFlux (s : Stream) (V : ℝ) (m : Component) : Vector
  | none => fun p => airContent s V m (chartWave s p)
  | some a => fun p =>
    ![s.u,chartWave s p,0] a * airContent s V m (chartWave s p) +
      airPressure s m a (![V+s.u,chartWave s p,0] a)

theorem air_chart_flux (s : Stream) (V A c : ℝ) (m : Component) :
    transport V 0 m (layer s V A (slip c)) = airChartFlux s V m := by
  funext b p
  have hw : wave s V p.1.1 (point V p) = chartWave s p := by
    simp [wave,phase,point,chartWave]
  rcases b with _|a
  · have hn : (none : Slot) ≠ timeX := by decide
    cases m <;> norm_num [transport,hn,current,mass,mom,total,axis,time,
      NormalTrace.j,NormalTrace.u,FrontHeat.E,FrontHeat.U,ContinuumEntropy.current,
      ContinuumEntropy.entropy,material,gas,layer,cell,air,hw,Fin.sum_univ_three,
      airChartFlux,airContent]
  have hu (q : NormalTrace.State D) : NormalTrace.u (axis (some a)).ν q = q.v a := by
    simp [NormalTrace.u,axis,ite_mul]
  cases m <;> simp only [transport,current,mom,total,ContinuumEntropy.current,mass,
    NormalTrace.j,hu] <;> fin_cases a <;>
    norm_num [timeX,axis,time,NormalTrace.u,FrontHeat.p,FrontHeat.E,FrontHeat.U,
      ContinuumEntropy.entropy,material,gas,layer,cell,air,hw,Fin.sum_univ_three,
      airChartFlux,airContent,airPressure,Matrix.cons_val] <;> ring

def airNormalRate (s : Stream) (m : Component) (p : Point) :=
  airSlope s m (chartWave s p) * Real.cos (p.1.2 / s.u - p.1.1)

def airChartRate (s : Stream) (m : Component) : Vector
  | none => fun p => -airNormalRate s m p
  | some a => fun p => ![airNormalRate s m p,0,0] a

theorem air_chart_derives (s : Stream) (V : ℝ) (m : Component) (p : Point) :
    Derives (airChartFlux s V m) (airChartRate s m) p := by
  have h := air_content_rate s V m (chartWave s p)
  rintro (_|a)
  · have hw := ((hasDerivAt_id' p.1.1).const_sub (p.1.2 / s.u)).sin.add_const
      (Real.sin p.2.2)
    convert h.comp p.1.1 hw using 1
    simp [airChartRate,airNormalRate]
  fin_cases a
  · have hw := (((hasDerivAt_id' p.1.2).div_const s.u).sub_const p.1.1).sin.add_const
      (Real.sin p.2.2)
    convert ((h.comp p.1.2 hw).const_mul s.u).add_const (airPressure s m 0 (V+s.u)) using 1
    simp [airChartRate,airNormalRate]
    field_simp [s.right.ne']
  · exact hasDerivAt_const p.2.1 (airChartFlux s V m (some 1) p)
  norm_num [airChartFlux,airChartRate,Matrix.cons_val]
  exact hasDerivAt_const _ _

theorem air_chart (s : Stream) (V A c : ℝ) (m : Component) :
    ∃ R : Vector, ∀ p : Point, Column (transport V 0 m (layer s V A (slip c))) R p ∧
      (∑ b, R b p) = 0 := by
  rw [air_chart_flux]
  refine ⟨airChartRate s m,fun p => ⟨⟨?_,?_,air_chart_derives s V m p⟩,?_⟩⟩
  · have hw : ContinuousAt (chartWave s) p := by unfold chartWave; fun_prop
    have he := (air_content_rate s V m (chartWave s p)).continuousAt.comp hw
    rintro (_|a)
    · exact he
    have hv (u : ℝ) : ContinuousAt (fun y => ![u,chartWave s y,0] a) p := by
      fin_cases a
      · exact continuousAt_const
      · exact hw
      exact continuousAt_const
    refine ((hv s.u).mul he).add ?_
    cases m with
    | energy => exact (hv (V+s.u)).const_mul s.P
    | _ => exact continuousAt_const
  · have hr : ContinuousAt (airNormalRate s m) p := by
      unfold airNormalRate
      cases m <;> simp only [airSlope,chartWave] <;> fun_prop
    rintro (_|a)
    · exact hr.neg
    fin_cases a
    · exact hr
    · exact continuousAt_const
    exact continuousAt_const
  simp [Fintype.sum_option,Fin.sum_univ_three,airChartRate]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.air_content_rate
#print axioms Kasumi.Bridge.air_chart_flux
#print axioms Kasumi.Bridge.air_chart_derives
#print axioms Kasumi.Bridge.air_chart
