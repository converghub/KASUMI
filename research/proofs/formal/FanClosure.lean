import BuriedTrace

/-! A common time-dependent resistance law with a continuous transition in the squared slip. Every phase has the same temperature and each adjacent pair does dissipative work. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open EulerRay PhaseDrag

def state {ρ P : ℝ} (h : 0 < ρ) (k : 0 < P) (u v w a : ℝ) (i : I) : State V :=
  ⟨j i*ρ,j i*P,![u,v+s i*a,w],mul_pos (SlipShock.j_pos i) h,mul_pos (SlipShock.j_pos i) k⟩

def factor (a : ℝ) := 5-2*min 2 (max 1 (a^2))
def coeff (t P a : ℝ) := 2*P*thin t*factor a/max (1/4) (a^2)
def link (t : ℝ) (q : I → State V) :=
  SlipLink.resistance (coeff t (q 0).p ((q 0).v 1-(q 1).v 1)) 1

theorem factor_ge (a : ℝ) : 1 ≤ factor a := by
  unfold factor
  linarith only [min_le_left (2:ℝ) (max 1 (a^2))]

theorem coeff_pos {t P a : ℝ} (h : 0 < P) : 0 < coeff t P a := by
  have hf : 0 < factor a := by linarith only [factor_ge a]
  have hδ := thin_pos t
  unfold coeff
  exact div_pos (by positivity) (lt_max_of_lt_left (by norm_num))

theorem drag_law (t : ℝ) (q : I → State V) : Law (link t q) := by
  let K := coeff t (q 0).p ((q 0).v 1-(q 1).v 1)
  have hk : 0 < K := coeff_pos (q 0).pressure
  have hh := SlipShock.law (show (0:ℝ)<1 by norm_num)
  exact ⟨fun i l => congrArg (fun x => x*K) (hh.1 i l),
    fun i l => mul_nonneg (hh.2 i l) hk.le⟩

theorem inner_coeff {a : ℝ} (h : 2 ≤ a^2) (t P : ℝ) :
    coeff t P a*a^2=2*P*thin t := by
  have hx : 0 < a^2 := by linarith only [h]
  rw [coeff,factor,max_eq_right (by linarith : (1:ℝ)/4 ≤ a^2),
    max_eq_right (by linarith : (1:ℝ) ≤ a^2),min_eq_left h,div_mul_cancel₀ _ hx.ne']
  ring

theorem outer_coeff {a : ℝ} (h : a^2 ∈ Icc (1/4:ℝ) 1) (t P : ℝ) :
    coeff t P a*a^2=6*P*thin t := by
  have hx : 0 < a^2 := by linarith only [h.1]
  rw [coeff,factor,max_eq_right h.1,max_eq_left h.2,min_eq_right (by norm_num),
    div_mul_cancel₀ _ hx.ne']
  ring

variable {ρ P : ℝ} (h : 0 < ρ) (k : 0 < P) (u v w a t : ℝ)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem fixed : link t (state h k u v w a) = SlipLink.resistance (coeff t P a) 1 := by
  simp [state,link,s,j]

theorem thermal (i : I) : temp (g L hL) (state h k u v w a) i = P/ρ := by
  have ht := SlipShock.j_pos i
  norm_num [temp,g,state]
  field_simp
  ring

theorem conduction (i : I) : lap Buried.mix (temp (g L hL) (state h k u v w a)) i = 0 := by
  simp [lap,thermal]

theorem force_law (i : I) : force (vel (state h k u v w a)) (link t (state h k u v w a)) i =
    ![0,j i*(s i*coeff t P a*a),0] := by
  rw [fixed]
  funext d
  fin_cases i <;> fin_cases d <;>
    norm_num [force,lap,vel,SlipLink.resistance,SlipShock.k,state,s,j,Fin.sum_univ_three]

theorem heat_share (i : I) : heat (vel (state h k u v w a)) (link t (state h k u v w a)) i =
    j i*coeff t P a*a^2/2 := by
  rw [fixed]
  fin_cases i <;>
    norm_num [heat,dist2,vel,SlipLink.resistance,SlipShock.k,state,s,j,Fin.sum_univ_three]
  ring

theorem sum_heat : friction (state h k u v w a) (link t (state h k u v w a)) = 2*coeff t P a*a^2 := by
  simp only [friction,heat_share]
  norm_num [Fin.sum_univ_three,j]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.factor_ge
#print axioms Kasumi.Fan.coeff_pos
#print axioms Kasumi.Fan.drag_law
#print axioms Kasumi.Fan.inner_coeff
#print axioms Kasumi.Fan.outer_coeff
#print axioms Kasumi.Fan.fixed
#print axioms Kasumi.Fan.thermal
#print axioms Kasumi.Fan.conduction
#print axioms Kasumi.Fan.force_law
#print axioms Kasumi.Fan.heat_share
#print axioms Kasumi.Fan.sum_heat
