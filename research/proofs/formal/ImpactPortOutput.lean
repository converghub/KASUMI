import ImpactPortBlind

/-! The measured output is the actual stopped internal energy increment. Freezing the initial velocities supplies a second output without momentum iterations. Summing the three signed channels reproduces each measurement. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def read (r : Rig) (T a b : ℝ) (m n j : ℕ) :=
  let u := amplitude r a b
  let h := meshStep T n
  let z := numerical u (mesh m (strength r a b)) r.d.ν r.d.k T h (approx u h j)
  CompareFV.increment z n

theorem increment_sum {d : Balance.Ledger} {u C κ ν k h : ℝ}
    (hd : Matched d u C ν k T) (hu : 0 < u) (hc : 0 ≤ κ)
    (hν : 0 ≤ ν) (hk : 0 ≤ k) (hh : 0 < h) (hn : 0 < n)
    (hT : grid 0 h n = T) (j : ℕ) :
    sumError (run d u κ ν k T h n j) =
      CompareFV.increment (numerical u κ ν k T h (approx u h j)) n := by
  have tr := comparison hu hc hν hk hh hT j
  have ht : 0 < T := hT ▸ elapsed hh hn
  obtain ⟨_,hx,hy,hz,_⟩ := Film.allocation hd.1 ht.le tr
  unfold sumError run
  rw [hx,hy,hz,hd.2.1,CompareFV.increment]
  ring

theorem read_sum (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    read r T a b m n j = sumError (budget r f c v T a b m n j) :=
  (increment_sum (match_band f v hD hb hT ht) (amplitude_positive r hb.ordered)
    (room hm (strength_pos r hb.ordered)).le r.d.viscosity.le r.d.stiffness.le
    (div_pos hT (Nat.cast_pos.mpr hn)) hn (last_step hn) j).symm

theorem double_gap (h : ℝ) (m n j : ℕ) (X : Channels) :
    sumError (lift h (2*m) n j X)-sumError (lift h m n j X) =
      (3/4)*threshold m n (X 2) (X 3) := by
  rw [total,total]
  unfold threshold weight face
  push_cast
  ring

include f v in
theorem detect (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    read r T a b m n j < read r T a b (2*m) n j := by
  have ht := hr.duration.le.trans (min_le_left _ _)
  have he (k : ℕ) (hk : 0 < k) : read r T a b k n j = _ :=
    (read_sum f v hr.fixed hb hr.start ht hk hn j).trans
      (congrArg sumError (band_lift f v hr.fixed hb hr.start ht hk hn j))
  obtain ⟨hf,hs,_⟩ := shear_pos f v hr hb
  rw [←sub_pos,he m hm,he _ (by positivity),double_gap]
  exact mul_pos (by norm_num) (price_positive hm hn hf hs)

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.increment_sum
#print axioms Kasumi.Impact.Port.read_sum
#print axioms Kasumi.Impact.Port.double_gap
#print axioms Kasumi.Impact.Port.detect
