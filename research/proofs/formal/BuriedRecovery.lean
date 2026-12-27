import BuriedSharp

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

def gauge (F : ℝ → ℝ) : Gauge := pressureGauge 0 F
def shift (v : ℝ) := v-1

theorem probe_integral {p : ℝ} (h : Admits a p) :
    cell h D b y α t (gauge probe) = 2*lag a t*rate p := by
  rw [gauge,pressure_read]
  norm_num [j,probe]
  have hp := (positive h)
  have he := (inside h t).2
  unfold shape rate
  field_simp
  linear_combination 2*(p-1)^2*(p+3)*he

theorem shift_integral {p : ℝ} (h : Admits a p) :
    cell h D b y α t (gauge shift) = 2*lag a t*(p+3) := by
  rw [gauge,pressure_read]
  norm_num [j,shift]
  linear_combination 2*(inside h t).2

theorem adjusted_integral (w : ℝ) {p : ℝ} (h : Admits a p) :
    cell h D b y α t (gauge (fun p => offset p w)) =
      2*lag a t*rate p + (-w)*(2*lag a t*(p+3)) := by
  rw [←probe_integral D b y α t h,←shift_integral D b y α t h]
  simp only [gauge,pressure_read,offset,shift]
  ring

def sample (w : ℝ) := read D b y α T t (gauge (fun p => offset p w))
def meanExcess := read D b y α T t (gauge shift)
def factor (a : Range) (s t : ℝ) := 2*t/lag a s

theorem sample_eq (w : ℝ) :
    sample D b y α T t w+w*meanExcess D b y α T t =
      2*lag a t*testSum T.points rate := by
  rw [sample,meanExcess,read,read,transform _ _ _ (fun p h => adjusted_integral D b y α t w h),
    transform _ _ _ (fun p h => shift_integral D b y α t h),test_add,test_scale,test_scale]
  ring

theorem recover (ht : t ∈ Icc 0 (window a)) {s : ℝ} (hs : 0 ≤ s) (w : ℝ) :
    readShock D b y α L hL T t = factor a s t*
      (sample D b y α T s w+w*meanExcess D b y α T s) := by
  rw [sample_eq,shock_sum _ _ _ _ _ _ _ _ ht,factor]
  have ha : 0 < lag a s := by unfold lag; have hh := window_pos a; positivity
  field_simp
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.probe_integral
#print axioms Kasumi.Buried.shift_integral
#print axioms Kasumi.Buried.adjusted_integral
#print axioms Kasumi.Buried.sample_eq
#print axioms Kasumi.Buried.recover
