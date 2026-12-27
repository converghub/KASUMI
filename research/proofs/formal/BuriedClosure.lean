import BuriedData

/-! One known, strictly positive nearest-neighbor drag law and pairwise heat exchange for every member. The law depends only on the instantaneous velocity difference. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

open EulerRay PhaseDrag
open PhaseAffine (dot)
def state {ρ p : ℝ} (h : 0 < ρ) (k : 0 < p) (u v a : ℝ) (i : I) : State V :=
  ⟨j i*ρ,j i*p,![u,v+s i*a,0],mul_pos (SlipShock.j_pos i) h,mul_pos (SlipShock.j_pos i) k⟩

def clip (a : ℝ) := max (1/2) (min 1 (a^2))
def coeff (a : ℝ) := 32/((9-clip a)*clip a)
def link (q : I → State V) :=
  SlipLink.resistance (coeff ((q 0).v 1 - (q 1).v 1)) 1
def mix : I → I → ℝ := fun _ _ => 1

theorem coeff_pos (a : ℝ) : 0 < coeff a := by
  have hl : 1/2 ≤ clip a := le_max_left _ _
  have hu : clip a ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  exact div_pos (by norm_num) (mul_pos (by linarith only [hu]) (by linarith only [hl]))

theorem drag_law (q : I → State V) : Law (link q) := by
  have hh := SlipShock.law (show (0:ℝ)<1 by norm_num)
  exact ⟨fun i l => congrArg (fun x => x * coeff ((q 0).v 1-(q 1).v 1)) (hh.1 i l),
    fun i l => mul_nonneg (hh.2 i l) (coeff_pos _).le⟩

theorem exchange_law : Law mix := ⟨fun _ _ => rfl,fun _ _ => zero_le_one⟩

variable {ρ p : ℝ} (h : 0 < ρ) (k : 0 < p) (u v a : ℝ)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem fixed : link (state h k u v a) = SlipLink.resistance (coeff a) 1 := by
  simp [state,link,s]

theorem thermal (i : I) : temp (g L hL) (state h k u v a) i = p/ρ := by
  have ht := SlipShock.j_pos i
  norm_num [temp,g,state]
  field_simp
  ring

theorem conduction (i : I) : lap mix (temp (g L hL) (state h k u v a)) i = 0 := by
  simp [lap,thermal]

theorem resistance (i : I) : force (vel (state h k u v a)) (link (state h k u v a)) i =
    ![0,j i*(s i*coeff a*a),0] := by
  rw [fixed]
  funext d
  fin_cases i <;> fin_cases d <;>
    norm_num [force,lap,vel,SlipLink.resistance,SlipShock.k,state,s,j,Fin.sum_univ_three]

theorem heat_share (i : I) : heat (vel (state h k u v a)) (link (state h k u v a)) i =
    j i*coeff a*a^2/2 := by
  rw [fixed]
  fin_cases i <;>
    norm_num [heat,dist2,vel,SlipLink.resistance,SlipShock.k,state,s,j,Fin.sum_univ_three]
  ring

theorem sum_heat : friction (state h k u v a) (link (state h k u v a)) = 2*coeff a*a^2 := by
  simp only [friction,heat_share]
  norm_num [Fin.sum_univ_three,j]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.coeff_pos
#print axioms Kasumi.Buried.drag_law
#print axioms Kasumi.Buried.exchange_law
#print axioms Kasumi.Buried.fixed
#print axioms Kasumi.Buried.thermal
#print axioms Kasumi.Buried.conduction
#print axioms Kasumi.Buried.resistance
#print axioms Kasumi.Buried.heat_share
#print axioms Kasumi.Buried.sum_heat
