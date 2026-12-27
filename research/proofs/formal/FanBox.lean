import FanColumn

/-! The full three-dimensional volume, including the affine velocity variation inside the co-moving transverse direction. The same vanishing drag holds for the unique volume-average state. -/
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

def boxEnergy (t : ℝ) := ∑ k,
  columnRead D B z α T t (fun q => FrontHeat.U (g L hL k) (q k))
def boxGain (t : ℝ) := boxEnergy D B z α L hL T t-boxEnergy D B z α L hL T 0

theorem column_internal (ht : 0 ≤ t) :
    columnRead D B z α T t (fun q => FrontHeat.U (g L hL i) (q i)) =
      testSum T.points (fun p => 4*(j i+span t*L i)+2*j i*(p+3)*lag a t) := by
  have he (w : ℝ) : read D B w α T t (fun q => FrontHeat.U (g L hL i) (q i)) =
      testSum T.points (fun p => 4*(j i+span t*L i)+2*j i*(p+3)*lag a t) :=
    transform T _ _ (fun _ h => stored h D B w α L hL i ht)
  simp only [columnRead,he,integral_const,smul_eq_mul]
  ring

theorem box_energy (ht : 0 ≤ t) :
    boxEnergy D B z α L hL T t =
      8*lag a t*Buried.powers T.points 1+T.points.length*(16+4*span t*(∑ i,L i)+24*lag a t) := by
  have he (i : I) := sum_affine T (fun p => 4*(j i+span t*L i)+2*j i*(p+3)*lag a t)
    (2*j i*lag a t) (4*(j i+span t*L i)+6*j i*lag a t) (by intro;ring)
  simp only [boxEnergy,fun k => column_internal D B z α L hL k T ht,he]
  norm_num [Fin.sum_univ_three,j]
  ring

theorem box_gain (ht : 0 ≤ t) : boxGain D B z α L hL T t=gain D B z α L hL T t := by
  rw [boxGain,box_energy _ _ _ _ _ _ _ ht,box_energy _ _ _ _ _ _ _ le_rfl,
    pressure_gain _ _ _ _ _ _ _ _ ht]
  unfold span lag
  ring

theorem box_law (ht : t ∈ Icc (0:ℝ) (window a)) :
    boxGain D B z α L hL T t =
      readWork D B z α L hL T t+readShock D B z α L hL T t+readDrag D B z α T t :=
  (box_gain D B z α L hL T ht.1).trans (train_budget D B z α L hL T t ht)

include hn
theorem column_iff (ht : t ∈ Icc (0:ℝ) (window a)) (q : Cell) :
    ConservesAverage (trainSize T t) (columnRead D B z α T t) q L hL ↔ q=column D B z α T t := by
  have hv : 0 < trainSize T t :=
    mul_pos (by positivity) (mul_pos (by norm_num) (span_pos ht.1))
  have he : ConservesAverage (trainSize T t) (columnRead D B z α T t) (column D B z α T t) L hL :=
    ⟨fun k => column_mass ht D B z α k T hn,
      fun k => column_momentum ht D B z α k T hn,
      fun k => column_energy ht D B z α L hL k T hn⟩
  exact ⟨fun hq => BuriedFV.unique_average L hL hv hq he,fun hq => hq.symm ▸ he⟩

theorem column_start (q : Cell) :
    ConservesAverage (trainSize T 0) (columnRead D B z α T 0) q L hL ↔ q=initialRow a D B z α := by
  rw [column_iff D B z α L hL T hn ⟨le_rfl,(window_pos a).le⟩,initial_column]

theorem column_erasure (ht : t ∈ Icc (0:ℝ) (window a)) (q : Cell)
    (hq : ConservesAverage (trainSize T t) (columnRead D B z α T t) q L hL) (ht' : 0<t) :
    (∀ k, heat (vel q) (autonomous q) k=0) ∧ 32*T.points.length*t < readDrag D B z α T t := by
  rw [(column_iff D B z α L hL T hn ht q).mp hq]
  exact ⟨fun _ => row_heat ..,(hidden_drag ht D B z α L hL T hn _
    (average_projection ht D B z α L hL T hn) ht').2⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.column_internal
#print axioms Kasumi.Fan.box_energy
#print axioms Kasumi.Fan.box_gain
#print axioms Kasumi.Fan.box_law
#print axioms Kasumi.Fan.column_iff
#print axioms Kasumi.Fan.column_start
#print axioms Kasumi.Fan.column_erasure
