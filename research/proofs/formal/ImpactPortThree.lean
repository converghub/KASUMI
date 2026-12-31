import ImpactPortProbe

/-! Complete inverse from increments to the three numerical errors, including a consistency identity on arbitrary noisy triples. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def observe (r : Rig) (T a b : ℝ) (m n j : ℕ) : Fin 3 → ℝ :=
  ![read r T a b m n j,read r T a b m n 0,read r T a b m (2*n) 0]

theorem half_step (T : ℝ) (n : ℕ) : meshStep T (2*n) = meshStep T n/2 := by
  unfold meshStep
  push_cast
  ring

theorem sampled (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    observe r T a b m n j =
      samples (meshStep T n) m n j (physicalChannels (report r f c v T a b)) := by
  have he (k l : ℕ) (hk : 0 < k) : read r T a b m k l = _ :=
    (read_sum f v hD hb hT ht hm hk l).trans
      (congrArg sumError (band_lift f v hD hb hT ht hm hk l))
  rw [observe,samples,he n j hn,he n 0 hn,he (2*n) 0 (by positivity),half_step]

theorem separate (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    infer (meshStep T n) n j (observe r T a b m n j) =
      triple (budget r f c v T a b m n j) := by
  rw [sampled f v hD hb hT ht hm hn,band_lift f v hD hb hT ht hm hn]
  exact three (div_pos hT (Nat.cast_pos.mpr hn)) hn hj m _

theorem conserves {h : ℝ} (hh : 0 < h) (hn : 0 < n) (hj : 0 < j)
    (y : Fin 3 → ℝ) : (∑ i, infer h n j y i) = y 0 := by
  rw [Fin.sum_univ_three]
  have e : gain h n j * excess h n j y = y 0-y 1 := mul_div_cancel₀ _ (gain_pos hh hn hj).ne'
  rw [gain_split] at e
  simp [infer]
  linarith only [e]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.half_step
#print axioms Kasumi.Impact.Port.sampled
#print axioms Kasumi.Impact.Port.separate
#print axioms Kasumi.Impact.Port.conserves
