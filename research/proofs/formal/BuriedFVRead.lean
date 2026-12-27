import BuriedFVLayer
import BuriedFVState

/-! Physical unit-area cell data at any time in the observation window. -/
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
variable (b : ℝ → ℝ) (y : ℝ) (i : I)
variable (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

include ht

theorem read_quad (c m n C M N : ℝ) (P : ℝ → ℝ) (hp : ∀ x, P x = (2*N)*x+P 0)
    (ψ : Gauge) (hs : reads ψ i (quad c m n) (quad C M N) P) :
    cell h D b y α t ψ =
    2*j i*(quad c m n (b y)*load a+n*α^2*load a^3/3+
      (quad C M N D+N)*load a+quad c m n (b y+s i*amp t)+quad C M N D+N/3)+
      4*P (j i)+16*N*j i*lag a t := by
  have hc : curvature (quad C M N) D = 2*N := by unfold curvature quad; ring
  rw [convert_cell h D b y α i _ _ _ _ ψ hs,observe h D b y α i _ _ _
    (by unfold quad; fun_prop),symmetric_base D α b y i a _ _ _ _ _ _ P ht.1,
    hc,linear_pressure h i P t hp]
  ring

theorem mass_projection :
    cell h D b y α t (fun Q => (Q i).ρ) = 4*(shadow a D (b y) α t i).ρ := by
  rw [read_quad D α b y i h ht 1 0 0 0 0 0 (fun _ => 0) (by simp) _
    (by intro Q _; simp [sensor,quad])]
  simp only [shadow,phase,density,quad]
  ring

theorem momentum_projection (k : V) :
    cell h D b y α t (fun Q => (Q i).ρ*(Q i).v k) =
      4*((shadow a D (b y) α t i).ρ*(shadow a D (b y) α t i).v k) := by
  fin_cases k
  · rw [read_quad D α b y i h ht 0 0 0 0 1 0 (fun _ => 0) (by simp) _
      (by intro Q _; simp [sensor,quad,mul_comm])]
    simp [shadow,phase,density,quad,flow]
    ring
  · rw [read_quad D α b y i h ht 0 1 0 0 0 0 (fun _ => 0) (by simp) _
      (by intro Q _; simp [sensor,quad,mul_comm])]
    simp [shadow,phase,density,quad,flow,projected]
    linear_combination -2*j i*s i*amp t*seed_mass a
  rw [read_quad D α b y i h ht 0 0 0 0 0 0 (fun _ => 0) (by simp) _
    (by intro Q hh; simp [sensor,quad,hh])]
  simp [shadow,phase,flow,quad]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.read_quad
#print axioms Kasumi.BuriedFV.mass_projection
#print axioms Kasumi.BuriedFV.momentum_projection
