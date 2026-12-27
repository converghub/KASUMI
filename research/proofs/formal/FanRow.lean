import FanTemperatures

/-! A cell indexed by the material coordinate of its transverse center. Constitutive coefficients coincide with the physical coefficients. The state constructor is total, and evaluated temperatures will be proved positive. -/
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

abbrev Temp := I → ℝ
def positive (T : Temp) : Prop := ∀ i, 0 < T i
def row (a : Range) (D B z t : ℝ) (T : Temp) : Cell := fun i =>
  let ρ := j i*BuriedFV.density a*thin t
  have hρ : 0 < ρ :=
    mul_pos (mul_pos (SlipShock.j_pos i) (BuriedFV.density_pos a)) (thin_pos t)
  ⟨ρ,ρ*(if 0<T i then T i else 1),![D,B,z],hρ,mul_pos hρ (by split <;> positivity)⟩
def size (t : ℝ) := 4*span t
def mass (a : Range) (i : I) := 4*j i*BuriedFV.density a
def kinetic (D B z : ℝ) := (D^2+B^2+z^2)/2
def extensive (a : Range) (D B z t : ℝ) (T : Temp) (L : I → ℝ) (i : I) :=
  mass a i*(T i+kinetic D B z)+size t*L i
def shadow (a : Range) (D B z α p t : ℝ) := row a D B (z*thin t) t (shadowT a α p t)
def powerSource (q : Cell) (i : I) :=
  heat (vel q) (autonomous q) i-lap Buried.mix (EulerRay.temp (g L hL) q) i-
    dot (q i).v (force (vel q) (autonomous q) i)

variable (a : Range) (t : ℝ) (T : Temp) (hp : positive T)

theorem row_heat : heat (vel (row a D B z t T)) (autonomous (row a D B z t T)) i=0 := by
  simp [heat,PhaseDrag.dist2,vel,row]

theorem row_force : force (vel (row a D B z t T)) (autonomous (row a D B z t T)) i=0 := by
  funext k
  simp [force,lap,vel,row]

theorem lap_profile (u d : ℝ) :
    lap Buried.mix (profile u d) i = 2*j i*mode i*d := by
  fin_cases i <;> norm_num [lap,Buried.mix,profile,mode,j,s,Fin.sum_univ_three] <;> ring

theorem row_mass (ht : 0 ≤ t) : size t*(row a D B z t T i).ρ=mass a i := by
  simp only [size,row,mass]
  linear_combination 4*j i*BuriedFV.density a*span_reciprocal ht

include hp
theorem row_pressure : (row a D B z t T i).p=j i*BuriedFV.density a*thin t*T i := by
  simp only [row,if_pos (hp i)]

theorem row_temp : EulerRay.temp (g L hL) (row a D B z t T) = T := by
  funext k
  have h₁ := SlipShock.j_pos k
  have h₂ := BuriedFV.density_pos a
  have h₃ := thin_pos t
  rw [EulerRay.temp,row_pressure _ _ _ _ _ _ _ hp]
  norm_num [g,row]
  field_simp

theorem row_source : powerSource L hL (row a D B z t T) i= -lap Buried.mix T i := by
  rw [powerSource,row_heat,row_force,row_temp _ _ _ _ _ _ _ _ hp]
  simp [dot]

theorem row_total (ht : 0 ≤ t) :
    size t*FrontHeat.E (g L hL i) (row a D B z t T i) = extensive a D B z t T L i := by
  rw [FrontHeat.E,FrontHeat.U,row_pressure _ _ _ _ _ _ _ hp]
  norm_num [g,row,Fin.sum_univ_three,extensive,kinetic,mass,size]
  linear_combination
    (4*j i*BuriedFV.density a*(T i+(D^2+B^2+z^2)/2))*span_reciprocal ht

theorem row_internal (ht : 0 ≤ t) :
    size t*FrontHeat.U (g L hL i) (row a D B z t T i) = mass a i*T i + size t*L i := by
  rw [FrontHeat.U,row_pressure _ _ _ _ _ _ _ hp]
  norm_num [g,mass,size]
  linear_combination 4*j i*BuriedFV.density a*T i*span_reciprocal ht

end Kasumi.Fan
#print axioms Kasumi.Fan.row_heat
#print axioms Kasumi.Fan.row_force
#print axioms Kasumi.Fan.lap_profile
#print axioms Kasumi.Fan.row_mass
#print axioms Kasumi.Fan.row_pressure
#print axioms Kasumi.Fan.row_temp
#print axioms Kasumi.Fan.row_source
#print axioms Kasumi.Fan.row_total
#print axioms Kasumi.Fan.row_internal
