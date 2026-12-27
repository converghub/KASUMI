import FanSmooth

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
open FrontHeat (Admissible RH revBoth shockBoth)
open NormalTrace (u)
open Buried (inward wave)
variable {a : Range} {p : ℝ} (h : Admits a p)
variable (D r B Z c t : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

def pre := state (mul_pos (rho_pre (strong h)) (thin_pos t))
  (mul_pos zero_lt_one (thin_pos t)) (D-r) B Z c i
def post := state (mul_pos (rho_post (strong h)) (thin_pos t))
  (mul_pos (Buried.positive h) (thin_pos t)) D B Z c i

theorem pressure_rise : (pre h D r B Z c t i).p < (post h D B Z c t i).p :=
  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (strong h) (thin_pos t)) (SlipShock.j_pos i)

theorem behind : u (inward r) (post h D B Z c t i)-wave D r p = speed p := by
  simp [u,inward,post,state,wave,Fin.sum_univ_three]

theorem leaving : NormalTrace.j (inward r) (wave D r p) (post h D B Z c t i) =
    j i*(p-1)*thin t := by
  rw [NormalTrace.j,behind,post,state]
  linear_combination j i*thin t*(Buried.mass_jump h).2

include hr
theorem ahead : u (inward r) (pre h D r B Z c t i)-wave D r p = 1+speed p := by
  simp [u,inward,pre,state,wave,Fin.sum_univ_three]
  linear_combination hr

theorem arriving : NormalTrace.j (inward r) (wave D r p) (pre h D r B Z c t i) =
    j i*(p-1)*thin t := by
  rw [NormalTrace.j,ahead h D r B Z c t hr,pre,state]
  linear_combination j i*thin t*(Buried.mass_jump h).1

theorem front_ok :
    Admissible (g L hL i) (inward r) (wave D r p)
      (pre h D r B Z c t i) (post h D B Z c t i) := by
  have hm := arriving h D r B Z c t hr i
  have hn := leaving h D r B Z c t i
  refine ⟨⟨hm.trans hn.symm,?_,?_⟩,Buried.unit_inward r hr,Or.inl
    ⟨pressure_rise ..,hm.symm ▸ mul_pos (mul_pos (SlipShock.j_pos i)
      (sub_pos.mpr (strong h))) (thin_pos t)⟩⟩
  · intro k
    rw [hm,hn]
    fin_cases k <;> simp [pre,post,inward,state,FrontHeat.p]
    ring
  rw [Buried.frame_energy,Buried.frame_energy,hm,hn,ahead h D r B Z c t hr,behind]
  simp [EulerRay.kinetic,pre,post,state,Fin.sum_univ_three,wave]
  linear_combination j i*(p-1)*thin t/2*hr - j i*thin t/2*Buried.speed_eq h

theorem heat_through :
    shockBoth (g L hL i) (inward r) (wave D r p)
      (pre h D r B Z c t i) (post h D B Z c t i) = j i*rate p*thin t/2 := by
  rw [SlipHeat.quadratic rfl (front_ok h D r B Z c t hr L hL i) (pressure_rise ..),
    arriving h D r B Z c t hr]
  simp only [pre,post,state,rate,compressed,upstream]
  have hm := sub_pos.mpr (strong h)
  have hp := Buried.positive h
  have hj := SlipShock.j_pos i
  have ht := thin_pos t
  field_simp
  ring

theorem work_through :
    revBoth (g L hL i) (inward r) (wave D r p) (pre h D r B Z c t i) (post h D B Z c t i) =
      j i*(p+1)*thin t/2-L i-j i*rate p*thin t/2 := by
  have hz := (FrontHeat.splitBoth (.inl (front_ok h D r B Z c t hr L hL i))).1
  rw [heat_through h D r B Z c t hr,FrontHeat.flux,FrontHeat.flux,
    ahead h D r B Z c t hr,behind] at hz
  norm_num [pre,post,state,FrontHeat.U,g] at hz ⊢
  linear_combination -hz + j i*thin t/2*Buried.speed_eq h

end Kasumi.Fan
#print axioms Kasumi.Fan.pressure_rise
#print axioms Kasumi.Fan.behind
#print axioms Kasumi.Fan.leaving
#print axioms Kasumi.Fan.ahead
#print axioms Kasumi.Fan.arriving
#print axioms Kasumi.Fan.front_ok
#print axioms Kasumi.Fan.heat_through
#print axioms Kasumi.Fan.work_through
