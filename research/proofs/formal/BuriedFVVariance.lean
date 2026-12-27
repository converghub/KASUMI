import BuriedFVProject
import BuriedFVLedger

/-! Per-phase Favre fluctuation energy as an explicit space integral, and its sign. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (u : Admits a p)

def fluctuation (q : Cell) (i : I) : Gauge :=
  fun Q => (Q i).ρ*(∑ k, ((Q i).v k-(q i).v k)^2)/2

def variance (a : Range) (p α t : ℝ) (i : I) :=
  j i*(load a+1/3+α^2*load a^3/3+(s i)^2*(1-seed a)*(1-8*t)-2*(p-1)*lag a t)

variable (ht : t ∈ Icc 0 (window a)) (i : I)
include ht
theorem centered_read :
    cell u D b y α t (fluctuation (shadow a D (b y) α t) i) =
      variance a p α t i := by
  let C := b y+s i*projected a t
  let F := quad (C^2/2) (-C) (1/2)
  let G := quad (D^2/2) (-D) (1/2)
  have hf : reads (fluctuation (shadow a D (b y) α t) i) i F G (fun _ => 0) := by
    intro Q hq
    simp [sensor,F,G,C,fluctuation,shadow,phase,flow,quad,Fin.sum_univ_three,hq]
    ring
  have hg : curvature G D = 1 := by unfold curvature G quad; ring
  rw [convert_cell u D b y α i _ _ _ _ _ hf,observe u D b y α i F G _
    (by unfold F quad; fun_prop),hg]
  unfold F G
  rw [symmetric_base D α b y i a _ _ _ _ _ _ _ ht.1]
  unfold C quad projected variance
  linear_combination j i*(s i)^2*(amp t)^2*seed a*seed_mass a +
    j i*(s i)^2*(1-seed a)*square_amp ht

theorem projection_identity :
    4*FrontHeat.U (g L hL i) (shadow a D (b y) α t i) - energyStore u D b y α L hL i t =
      cell u D b y α t (fluctuation (shadow a D (b y) α t) i) := by
  rw [centered_read D α b y u ht,shadow,internal D (b y) α L hL (projection_box ht),
    projection_mean α ht,stored]
  unfold variance density lag spread
  linear_combination 2*j i*scaled_cold a α +
    j i*(4*t + (s i)^2*(1-seed a)*(1-8*t))*seed_mass a

include u
theorem variance_pos : 0 < variance a p α t i := by
  have hl : lag a t < 1/2 := by unfold lag; linarith only [ht.2,window_lt a]
  have hm : p-1 < load a := by
    unfold load Buried.guard
    linarith only [u.2,strong u]
  have hn : 2*(p-1)*lag a t < load a :=
    lt_trans (by linarith only [mul_lt_mul_of_pos_left hl (sub_pos.mpr (strong u))]) hm
  have hh : 0 < load a := by linarith only [load_gt a]
  have hi : 0 ≤ 1-seed a := by linarith only [(seed_bounds a).2]
  have hp := (positive_amp ht).1
  apply mul_pos (SlipShock.j_pos i)
  linarith only [hn,show 0 ≤ α^2*load a^3/3 by positivity,
    show 0 ≤ (s i)^2*(1-seed a)*(1-8*t) by positivity]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.centered_read
#print axioms Kasumi.BuriedFV.projection_identity
#print axioms Kasumi.BuriedFV.variance_pos
