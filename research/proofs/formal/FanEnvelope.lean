import FanContrastZ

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

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

variable (D B z α c r : ℝ) (hr : r^2=1) (i : I)

open BuriedFV (copies)
local notation "copiesOf" => BuriedFV.replicate
variable (ξ : ℝ)

def repeatedTrain (N : ℕ) : AtlasAt :=
  labBuild D ξ N (fun k => tileSample hp D α (site ξ k.val))

theorem tile_eq {p q : ℝ} (hp : Admits a p) (hq : Admits a q) (he : p=q) :
    tileSample hp D α c=tileSample hq D α c := by subst q; rfl

theorem repeated_sample (N : ℕ) :
    sampleAt D α (copiesOf N hp) ξ = repeatedTrain hp D α ξ N := by
  have he : (fun k : Index (copiesOf N hp) => tileSample (ok (copiesOf N hp) k) D α (site ξ k.val)) =
      fun k => tileSample hp D α (site ξ k.val) := by
    funext k
    apply tile_eq
    exact (List.mem_replicate.mp ((copiesOf N hp).points.get_mem k)).2
  rw [sampleAt,he]
  exact congrArg (repeatedTrain hp D α ξ) (copies N hp)

def repeatedZ (N : ℕ) (t X : ℝ) :=
  let Q := repeatedTrain hp D α ξ N t X
  (value D B z Q.1 t Q.2 i).v 2

include hle ht
theorem repeated_contrast (N : ℕ) (X : ℝ) :
    |repeatedZ hq D B z α i ξ N t X-repeatedZ hp D B z α i ξ N t X| ≤
      |α| * thin t * excursion a p q := by
  induction N with
  | zero =>
    rw [show repeatedZ hq D B z α i ξ 0 t X=repeatedZ hp D B z α i ξ 0 t X from rfl,
      sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (thin_pos _).le) (excursion_nonneg hp hq hle)
  | succ n ih =>
    simp only [repeatedZ,repeatedTrain,labBuild]
    split
    · exact ih
    exact tile_contrast hp hq hle ht D B z α _ i X

theorem full_contrast (N : ℕ) (X : ℝ) :
    |laboratoryZ D B z α i (copiesOf N hq) ξ t X-
      laboratoryZ D B z α i (copiesOf N hp) ξ t X| ≤ |α| * thin t * excursion a p q := by
  simp only [laboratoryZ,stateAt,repeated_sample]
  exact repeated_contrast hp hq hle ht D B z α i ξ N X

omit hle in
include hp in
theorem reference_contrast (N : ℕ) (X : ℝ) :
    |laboratoryZ D B z α i (copiesOf N hp) ξ t X-
      laboratoryZ D B z α i (copiesOf N (lower_admits a)) ξ t X| ≤
    |α| * thin t * lever a a.lo * (upstream p-upstream a.lo) := by
  rw [mul_assoc (|α| * thin t)]
  exact full_contrast (lower_admits a) hp hp.1 ht D B z α i ξ N X

end Kasumi.Fan
#print axioms Kasumi.Fan.tile_eq
#print axioms Kasumi.Fan.repeated_sample
#print axioms Kasumi.Fan.repeated_contrast
#print axioms Kasumi.Fan.full_contrast
#print axioms Kasumi.Fan.reference_contrast
