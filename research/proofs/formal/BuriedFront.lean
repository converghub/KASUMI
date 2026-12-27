import BuriedShear

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D r c : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)
open FrontHeat (Admissible RH revBoth shockBoth)
open NormalTrace (u)

def inward (r : ℝ) : V → ℝ := ![-r,0,0]
def wave (D r p : ℝ) := -r*D-speed p
def pre := state (rho_pre (strong h)) zero_lt_one (D-r) c 0 i
def post := state (rho_post (strong h)) (positive h) D c 0 i

theorem pressure_rise : (pre h D r c i).p < (post h D c i).p :=
  (mul_lt_mul_of_pos_left (strong h) (SlipShock.j_pos i))

theorem behind : u (inward r) (post h D c i)-wave D r p = speed p := by
  simp [u,inward,post,state,wave,Fin.sum_univ_three]

theorem leaving : NormalTrace.j (inward r) (wave D r p) (post h D c i) = j i*(p-1) := by
  rw [NormalTrace.j,behind,post,state]
  exact (mul_assoc _ _ _).trans (congrArg (j i * ·) (mass_jump h).2)

include hr
theorem unit_inward : (∑ k, (inward r k)^2) = 1 := by
  simp [inward,Fin.sum_univ_three,hr]

theorem ahead : u (inward r) (pre h D r c i)-wave D r p = 1+speed p := by
  simp [u,inward,pre,state,wave,Fin.sum_univ_three]
  linear_combination hr

theorem arriving : NormalTrace.j (inward r) (wave D r p) (pre h D r c i) = j i*(p-1) := by
  rw [NormalTrace.j,ahead h D r c hr,pre,state]
  exact (mul_assoc _ _ _).trans (congrArg (j i * ·) (mass_jump h).1)

omit hr in
theorem frame_energy (q : State V) (n : V → ℝ) (z : ℝ) :
    (u n q-z)*FrontHeat.E (g L hL i) q + FrontHeat.p (g L hL i) q*u n q =
      2*q.p*(u n q-z) + NormalTrace.j n z q*EulerRay.kinetic q.v +
        z*(q.p-L i) := by
  norm_num [FrontHeat.E,FrontHeat.p,FrontHeat.U,g,NormalTrace.j,EulerRay.kinetic]
  ring

omit hr in
include h in
theorem speed_eq : 2*(p-1)*speed p = p+3 := by
  have hx := sub_pos.mpr (strong h)
  unfold speed
  field_simp

theorem front_ok :
    Admissible (g L hL i) (inward r) (wave D r p) (pre h D r c i) (post h D c i) := by
  have hm := arriving h D r c hr i
  have hn := leaving h D r c i
  refine ⟨⟨hm.trans hn.symm,?_,?_⟩,unit_inward r hr,Or.inl
    ⟨pressure_rise h D r c i,hm.symm ▸ mul_pos (SlipShock.j_pos i) (sub_pos.mpr (strong h))⟩⟩
  · intro k
    rw [hm,hn]
    fin_cases k <;> simp [pre,post,inward,state,FrontHeat.p]
    ring
  rw [frame_energy,frame_energy,hm,hn,ahead h D r c hr,behind]
  simp [EulerRay.kinetic,pre,post,state,Fin.sum_univ_three,wave]
  linear_combination j i*(p-1)/2*hr - j i/2*speed_eq h

end Kasumi.Buried
#print axioms Kasumi.Buried.pressure_rise
#print axioms Kasumi.Buried.behind
#print axioms Kasumi.Buried.leaving
#print axioms Kasumi.Buried.unit_inward
#print axioms Kasumi.Buried.ahead
#print axioms Kasumi.Buried.arriving
#print axioms Kasumi.Buried.frame_energy
#print axioms Kasumi.Buried.speed_eq
#print axioms Kasumi.Buried.front_ok
