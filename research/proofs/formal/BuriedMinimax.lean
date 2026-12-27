import BuriedHistory

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {d x : ℝ} {n : ℕ}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (T : Train a) (t : ℝ) (k : Fits a d n x)

def worst (u v c : ℝ) := max |u-c| |v-c|

theorem radius (u v c : ℝ) :
    worst u v c = |u-v|/2+|c-(u+v)/2| := by
  unfold worst
  rcases le_total v u with h|h <;> rcases le_total ((u+v)/2) c with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonpos (by linarith : v-c ≤ 0),max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr he),
      abs_of_nonneg (by linarith : 0 ≤ u-c),max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonpos (by linarith : u-c ≤ 0),max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr he),
      abs_of_nonneg (by linarith : 0 ≤ v-c),max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring

def loss (n : ℕ) (est : History a n → ℝ) :=
  |readShock D b y α L hL T t-est (history D b y α L hL T n)|

theorem obstruction (hn : 1 ≤ n) (ht : t ∈ Icc 0 (window a)) (est : History a n → ℝ) :
    max (loss D b y α L hL (train k false) t n est)
      (loss D b y α L hL (train k true) t n est) =
      32*t*separated d n x + |est (history D b y α L hL (train k true) n) -
        (readShock D b y α L hL (train k false) t+readShock D b y α L hL (train k true) t)/2| := by
  have hv := separated_pos d n x k.pos (a.strong.trans_le k.lo)
  have hz := ht.1
  rw [loss,loss,same_history D b y α L hL k hn]
  have hr := radius (readShock D b y α L hL (train k false) t)
    (readShock D b y α L hL (train k true) t) (est (history D b y α L hL (train k true) n))
  rw [shock_gap _ _ _ _ _ _ t k ht hn,abs_of_nonneg (by positivity)] at hr
  unfold worst at hr
  linarith only [hr]

end Kasumi.Buried
#print axioms Kasumi.Buried.radius
#print axioms Kasumi.Buried.obstruction
