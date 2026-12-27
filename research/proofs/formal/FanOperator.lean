import FanALE

/-! Moving cell balances per tile for mass, all momentum components and total energy. The first Picard iterate evaluates the same implicit residual after pulling the old intensive temperature and velocity to the new geometry. -/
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

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

def stock (t : ℝ) (q : Cell) (i : I) := size t*(q i).ρ
def impulse (t : ℝ) (q : Cell) (i : I) (k : V) := stock t q i*(q i).v k
def content (t : ℝ) (q : Cell) (i : I) := size t*FrontHeat.E (g L hL i) (q i)
def thermalStore (t : ℝ) (q : Cell) := ∑ i, size t*FrontHeat.U (g L hL i) (q i)
def volumeGain (a : Range) (t : ℝ) (q : Cell) :=
  thermalStore L hL t q-thermalStore L hL 0 (initialRow a D B z α)
def pull (t u : ℝ) (q : Cell) : Cell := fun i =>
  let r := max (1/2) (span t)*thin u
  have hr : 0 < r := mul_pos (lt_max_of_lt_left (by norm_num)) (thin_pos u)
  ⟨(q i).ρ*r,(q i).p*r,(q i).v,mul_pos (q i).density hr,mul_pos (q i).pressure hr⟩

structure ALEAt (q : ℝ → Cell) (t : ℝ) : Prop where
  continuity : ∀ i, HasDerivAt (fun u => stock u (q u) i) (massRate D B z t (q t) i) t
  momentum : ∀ i k, HasDerivAt (fun u => impulse u (q u) i k) (momRate D B z L hL t (q t) i k) t
  total : ∀ i, HasDerivAt (fun u => content L hL u (q u) i) (energyRate D B z L hL t (q t) i) t

structure ALEStep (t h : ℝ) (q r e : Cell) : Prop where
  continuity : ∀ i, stock (t+h) r i-stock t q i=h*massRate D B z (t+h) e i
  momentum : ∀ i k, impulse (t+h) r i k-impulse t q i k=h*momRate D B z L hL (t+h) e i k
  total : ∀ i, content L hL (t+h) r i-content L hL t q i=h*energyRate D B z L hL (t+h) e i

abbrev Back (t h : ℝ) (q r : Cell) := ALEStep D B z L hL t h q r r
abbrev Picard (t h : ℝ) (q r : Cell) := ALEStep D B z L hL t h q r (pull t (t+h) q)

def Kinematics (a : Range) (t : ℝ) (q : Cell) :=
  (∀ i, stock t q i=mass a i) ∧ (∀ i, (q i).v=(![D,B,z] : V → ℝ))

theorem stock_positive (q : Cell) (ht : 0 ≤ t) : 0 < stock t q i :=
  mul_pos (mul_pos (by norm_num) (span_pos ht)) (q i).density

theorem density_from_mass {q : Cell} (ht : 0 ≤ t) (hs : stock t q i=mass a i) :
    (q i).ρ=weight a i*thin t := by
  have hf := span_pos ht
  unfold stock mass size at hs
  unfold weight
  apply mul_left_cancel₀ hf.ne'
  linear_combination hs/4 - j i*BuriedFV.density a*span_reciprocal ht

theorem thermal_positive (q : Cell) : positive (temperatureOf q) :=
  fun i => div_pos (q i).pressure (q i).density

theorem reconstruct_row {q : Cell} (ht : 0 ≤ t) (hq : Kinematics D B z a t q) :
    q=row a D B z t (temperatureOf q) := by
  apply BuriedFV.cell_ext
  · exact fun i => density_from_mass i ht (hq.1 i)
  · exact funext hq.2
  intro i
  rw [row_pressure _ _ _ _ _ _ _ (thermal_positive q),←BuriedFV.exact_temperature q,
    density_from_mass i ht (hq.1 i)]
  rfl

theorem pull_row (a : Range) (u : ℝ) (T : Temp) (ht : 0 ≤ t) :
    pull t u (row a D B z t T)=row a D B z u T := by
  apply BuriedFV.cell_ext
  · intro i
    simp only [pull,row,max_eq_right (by unfold span;linarith only [ht] : 1/2 ≤ span t)]
    linear_combination j i*BuriedFV.density a*thin u*span_reciprocal ht
  · rfl
  intro i
  simp only [pull,row,max_eq_right (by unfold span;linarith only [ht] : 1/2 ≤ span t)]
  linear_combination j i*BuriedFV.density a*(if 0<T i then T i else 1)*thin u*span_reciprocal ht

theorem row_mechanics (a : Range) (T : Temp) (ht : 0 ≤ t) :
    Kinematics D B z a t (row a D B z t T) :=
  ⟨fun _ => row_mass _ _ _ _ _ _ _ ht,fun _ => rfl⟩

theorem stock_unclip (t : ℝ) (ht : -(1:ℝ)/2 < t) :
    span t * thin t=1 := by
  rw [Buried.thin,span,max_eq_right (by linarith only [ht]),mul_inv_cancel₀ (by linarith only [ht])]

theorem content_identity (q : Cell) (t : ℝ) :
    content L hL t q i =
      stock t q i*(temperatureOf q i+EulerRay.kinetic (vel q i))+size t*L i := by
  change size t*BuriedFV.totalE L hL q i=_
  rw [BuriedFV.energy_value]
  unfold stock
  linear_combination -size t*BuriedFV.exact_temperature q i

end Kasumi.Fan
#print axioms Kasumi.Fan.stock_positive
#print axioms Kasumi.Fan.density_from_mass
#print axioms Kasumi.Fan.thermal_positive
#print axioms Kasumi.Fan.reconstruct_row
#print axioms Kasumi.Fan.pull_row
#print axioms Kasumi.Fan.row_mechanics
#print axioms Kasumi.Fan.stock_unclip
#print axioms Kasumi.Fan.content_identity
