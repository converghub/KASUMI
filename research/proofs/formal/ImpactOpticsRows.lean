import ImpactOpticsCorners

/-! A six-row rational certificate for all positive step sizes, all positive mesh counts and all finite stopping times. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

abbrev Matrix5 (K : Type) := Fin 5 → Fin 5 → K

variable {K : Type} [Field K]

def combination (M : Matrix5 K) (j : Fin 5) := M 1 j+M 2 j/4-M 3 j/28

def rowSize [LinearOrder K] (u : Fin 5 → K) := ∑ j, |u j|

def safeRows [LinearOrder K] (M : Matrix5 K) (a : K) :=
  (∀ i, rowSize (M i) ≤ a) ∧ rowSize (combination M) ≤ a

def applyRow (u : Heat) (p : ℝ) (y : Heat) := (∑ j, u j*y j)/p

def recoverHeat (M : Matrix5 ℝ) (p : ℝ) (y : Heat) := fun i => applyRow (M i) p y

theorem row_size (hp : 0 < p) {u : Heat} (hu : rowSize u ≤ R) (hy : ∀ j, |y j| ≤ ε) :
    |applyRow u p y| ≤ R/p*ε := by
  have hε := (abs_nonneg _).trans (hy 0)
  rw [applyRow,abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu hε))
  rw [rowSize,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)

theorem combo_eq (M : Matrix5 ℝ) (p : ℝ) (y : Heat) :
    combo (recoverHeat M p y) = applyRow (combination M) p y := by
  simp only [combo,recoverHeat,applyRow,combination,sub_mul,add_mul,div_mul_eq_mul_div,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div]
  ring

theorem rows_guard (hp : 0 < p) {M : Matrix5 ℝ} (hs : safeRows M R)
    (hy : ∀ j, |y j| ≤ ε) : guard (recoverHeat M p y) (R/p*ε) :=
  ⟨fun i => row_size hp (hs.1 i) hy,by rw [combo_eq]; exact row_size hp hs.2 hy⟩

theorem all_runs (hp : 0 < p) (hT : 0 < T) {M : Matrix5 ℝ} (hs : safeRows M R)
    (hy : ∀ j, |y j-x j| ≤ ε) (d : Grid) (i : Fin 8) :
    |lift (meshStep T d.n) d.m d.n d.j (recoverHeat M p y) i -
      lift (meshStep T d.n) d.m d.n d.j (recoverHeat M p x) i| ≤ R/p*ε := by
  let L := projection (meshStep T d.n) d.m d.n d.j
  have he : recoverHeat M p (y-x) = recoverHeat M p y-recoverHeat M p x := by
    funext k
    simp [recoverHeat,applyRow,mul_sub,Finset.sum_sub_distrib,sub_div]
  change |(L _-L _) i| ≤ _
  rw [←map_sub,←he]
  exact propagate (div_pos hT (Nat.cast_pos.mpr d.steps)) d.layers d.steps d.j
    (rows_guard hp hs hy) i

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.row_size
#print axioms Kasumi.Impact.Port.Optics.combo_eq
#print axioms Kasumi.Impact.Port.Optics.rows_guard
#print axioms Kasumi.Impact.Port.Optics.all_runs
