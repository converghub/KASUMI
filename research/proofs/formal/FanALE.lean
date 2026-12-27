import FanBox

/-! Conservative finite-volume operator divided by the number of tiles. Opposite x and y faces have translated copies. The expanding faces reconstruct the affine transverse velocity, with a jump in grid speed of one across each moving cell. -/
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

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open EulerRay (Axis mom total)
open BuriedFV (temperatureOf weight)
variable (q : Cell) (k : V)

def xAxis (D : ℝ) : Axis V := ⟨![1,0,0],D⟩
def yAxis (B : ℝ) : Axis V := ⟨![0,1,0],B⟩
def zAxis (z : ℝ) : Axis V := ⟨![0,0,1],z⟩
def liftState (q : State V) (w : ℝ) : State V :=
  {q with v := ![q.v 0,q.v 1,q.v 2+w]}

def outflow (D B z t : ℝ) (q : State V) (φ : Axis V → State V → ℝ) :=
  span t*(φ (xAxis D) q-φ (xAxis D) q)+size t*(φ (yAxis B) q-φ (yAxis B) q)+
  4*(φ (zAxis (z+1/2)) (liftState q (1/2))-φ (zAxis (z-1/2)) (liftState q (-1/2)))

def massRate (t : ℝ) (q : Cell) (i : I) := -outflow D B z t (q i) EulerRay.mass
def momRate (t : ℝ) (q : Cell) (i : I) (k : V) :=
  -outflow D B z t (q i) (fun n Q => mom (g L hL i) n Q k) -
    size t * force (vel q) (autonomous q) i k
def energyRate (t : ℝ) (q : Cell) (i : I) :=
  -outflow D B z t (q i) (total (g L hL i)) +size t*powerSource L hL q i
def bias (k : V) : ℝ := (![0,0,1] : V → ℝ) k

theorem mass_flux (t : ℝ) : massRate D B z t q i=0 := by
  norm_num [massRate,outflow,EulerRay.mass,zAxis,liftState,NormalTrace.j,NormalTrace.u,
    Fin.sum_univ_three]
  ring

theorem momentum_flux (t : ℝ) :
    momRate D B z L hL t q i k =
      -4*(q i).ρ*((q i).v k-(![D,B,z] : V → ℝ) k)*bias k -
        size t * lap (autonomous q) (BuriedFV.col q k) i := by
  unfold BuriedFV.col
  fin_cases k <;>
    norm_num [momRate,outflow,mom,EulerRay.mass,zAxis,liftState,NormalTrace.j,NormalTrace.u,
      Fin.sum_univ_three,FrontHeat.p,bias,force,BuriedFV.col,vel] <;> ring!

theorem energy_flux (t : ℝ) :
    energyRate D B z L hL t q i =
      -4*((q i).ρ*((q i).v 2-z)*(q i).v 2+(q i).p-L i)+size t*powerSource L hL q i := by
  norm_num [energyRate,outflow,total,zAxis,liftState,NormalTrace.u,Fin.sum_univ_three,
    FrontHeat.p,FrontHeat.E,FrontHeat.U,g]
  ring

theorem bias_nonneg (k : V) : 0 ≤ bias k := by fin_cases k <;> norm_num [bias]

variable (a : Range) (t : ℝ) (T : Temp) (hp : positive T)
theorem row_momentum_rate : momRate D B z L hL t (row a D B z t T) i k=0 := by
  rw [momentum_flux]
  simp [row,lap,BuriedFV.col]

def cooling (a : Range) (t : ℝ) (T : Temp) (i : I) :=
  -thin t*T i-span t*lap Buried.mix T i/weight a i

include hp in
theorem row_energy_rate :
    energyRate D B z L hL t (row a D B z t T) i=mass a i*cooling a t T i+4*L i := by
  rw [energy_flux,row_source _ _ _ _ _ _ _ _ _ hp,row_pressure _ _ _ _ _ _ _ hp]
  have hj := SlipShock.j_pos i
  have hρ := BuriedFV.density_pos a
  simp [row,cooling,weight,size,mass]
  field_simp
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.mass_flux
#print axioms Kasumi.Fan.momentum_flux
#print axioms Kasumi.Fan.energy_flux
#print axioms Kasumi.Fan.bias_nonneg
#print axioms Kasumi.Fan.row_momentum_rate
#print axioms Kasumi.Fan.row_energy_rate
