import FanFilter

/-! The actual three-dimensional control volume has length 4N, unit homogeneous width and moving transverse thickness 1+t. Integrating the affine transverse velocity adds exactly 1/24 to all projected temperatures. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

variable (T : Train a) (hn : 0 < T.points.length)

def columnRead (t : ℝ) (ψ : Gauge) :=
  ∫ w in (-1/2:ℝ)..1/2, read D B ((z+w)*span t) α T t ψ
def columnT (a : Range) (α p t : ℝ) (i : I) := shadowT a α p t i+1/24
def column (t : ℝ) := row a D B z t (columnT a α (average T) t)
def initialMean (a : Range) (α : ℝ) := startMean a α+1/24
def initialT (a : Range) (α : ℝ) := profile (initialMean a α) (startGap a)
def initialRow (a : Range) (D B z α : ℝ) := row a D B z 0 (initialT a α)

theorem initial_column : column D B z α T 0=initialRow a D B z α := by
  have he : columnT a α (average T) 0=initialT a α := by
    funext k
    rw [columnT,shadow_zero,initialT,initialMean,profile,profile]
    ring
  rw [column,he,initialRow]

theorem column_floor (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a)) :
    positive (columnT a α p t) := by
  intro k
  unfold columnT
  linarith only [shadow_floor α k h ht]

theorem average_quadratic (c m n : ℝ) :
    (∫ w in (-1/2:ℝ)..1/2, quad c m n (z+w))=quad c m n z+n/12 := by
  simpa only [one_mul] using
    (BuriedFV.affine_integral c m n z 1 (-1/2) (1/2)).trans
      (show BuriedFV.antideriv c m n z 1 (1/2)-BuriedFV.antideriv c m n z 1 (-1/2)
        = quad c m n z+n/12 by unfold BuriedFV.antideriv; ring)

theorem vertical_shift (w : ℝ) (ht : 0 ≤ t) :
    filtered D B ((z+w)*span t) α T t=row a D B (z+w) t (shadowT a α (average T) t) := by
  rw [filtered,shadow,mul_assoc,span_reciprocal ht,mul_one]

include ht hn
theorem column_mass :
    columnRead D B z α T t (fun q => (q i).ρ) = trainSize T t*(column D B z α T t i).ρ := by
  simp only [columnRead,fun w => (average_projection ht D B ((z+w)*span t) α (fun _ => 0) (fun _ => le_rfl) T hn).1 i,
    filtered,shadow,row,integral_const,smul_eq_mul,column]
  ring

theorem column_momentum (k : V) :
    columnRead D B z α T t (fun q => (q i).ρ*(q i).v k) =
      trainSize T t*((column D B z α T t i).ρ*(column D B z α T t i).v k) := by
  simp only [columnRead,fun w =>
    (average_projection ht D B ((z+w)*span t) α (fun _ => 0) (fun _ => le_rfl) T hn).2.1 i k,
    fun w => vertical_shift D B z α T w ht.1,column,row]
  fin_cases k
  · norm_num [integral_const,smul_eq_mul]
  · norm_num [integral_const,smul_eq_mul]
  have hq : (∫ w in (-1/2:ℝ)..1/2, (z+w))=z := by
    simpa [quad] using average_quadratic z 0 1 0
  simp [integral_const_mul, one_div] at hq ⊢
  exact Or.inl (Or.inl hq)

theorem column_energy :
    columnRead D B z α T t (fun q => FrontHeat.E (g L hL i) (q i)) =
      trainSize T t * FrontHeat.E (g L hL i) (column D B z α T t i) := by
  have hp : positive (shadowT a α (average T) t) :=
    fun k => shadow_floor α k (admissible_mean T hn) ht
  have hh := column_floor α (admissible_mean T hn) ht
  simp only [columnRead,fun w =>
    (average_projection ht D B ((z+w)*span t) α L hL T hn).2.2 i,
    fun w => vertical_shift D B z α T w ht.1,column,trainSize,mul_assoc,
    fun w => row_total D B (z+w) L hL i a t _ hp ht.1,row_total D B z L hL i a t _ hh ht.1,
    integral_const_mul]
  let c := extensive a D B 0 t (shadowT a α (average T) t) L i
  have he (w : ℝ) : extensive a D B (z+w) t (shadowT a α (average T) t) L i=
      quad c 0 (mass a i/2) (z+w) := by unfold c extensive quad kinetic; ring
  simp only [he,average_quadratic]
  unfold quad c extensive kinetic columnT
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.initial_column
#print axioms Kasumi.Fan.column_floor
#print axioms Kasumi.Fan.average_quadratic
#print axioms Kasumi.Fan.vertical_shift
#print axioms Kasumi.Fan.column_mass
#print axioms Kasumi.Fan.column_momentum
#print axioms Kasumi.Fan.column_energy
