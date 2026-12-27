import FanBands
import FanTrain

/-! A train contributes two scalar section integrals of the regular curl and slip. Neither moment order nor the number of integrated channels grows with the tile count. -/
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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (ha : α ≠ 0)

variable (T : Train a)

def double (t : ℝ) := bands h D B z α 1 t ++ bands h D B z α (-1) t
def layout (t : ℝ) := (T.points.pmap (fun _ h => double h D B z α t) T.valid).flatten
def signals (t : ℝ) := observePair (layout D B z α T t)
def expected (t : ℝ) : Channels :=
  (4*lag a t*testSum T.points rate,4*lag a t*testSum T.points partner)

theorem observe_append (U V : List Band) :
    observePair (U++V)=observePair U+observePair V := by
  rw [observePair,List.map_append,List.sum_append]
  rfl

include ht ha
theorem double_read :
    observePair (double h D B z α t)=(4*lag a t*rate p,4*lag a t*partner p) := by
  rw [double,observe_append,bands_read h ht D B z α _ (by norm_num) ha,
    bands_read h ht D B z α _ (by norm_num) ha]
  ext <;> simp <;> ring

theorem controlled_layout : ∀ b ∈ layout D B z α T t, controlled a b := by
  rcases T with ⟨xs,hv⟩
  induction xs with
  | nil => simp [layout]
  | cons p xs ih =>
    let hp := hv p List.mem_cons_self
    let hv' : ∀ x ∈ xs, Admits a x := fun x hx => hv x (List.mem_cons_of_mem p hx)
    intro b hb
    change b ∈ double hp D B z α t ++ layout D B z α ⟨xs,hv'⟩ t at hb
    rcases List.mem_append.mp hb with he|he
    · rcases List.mem_append.mp he with h₁|h₂
      · exact bands_regular hp ht D B z α 1 (by norm_num) ha b h₁
      exact bands_regular hp ht D B z α (-1) (by norm_num) ha b h₂
    exact ih hv' b he

theorem signals_exact : signals D B z α T t=expected T t := by
  rcases T with ⟨xs,hv⟩
  induction xs with
  | nil => simp [signals,observePair,layout,expected,testSum]
  | cons p xs ih =>
    let hp := hv p List.mem_cons_self
    let hv' : ∀ x ∈ xs, Admits a x := fun x hx => hv x (List.mem_cons_of_mem p hx)
    change observePair (double hp D B z α t ++ layout D B z α ⟨xs,hv'⟩ t)=_
    rw [observe_append,double_read hp ht D B z α ha,
      show observePair (layout D B z α ⟨xs,hv'⟩ t) =_ from ih hv']
    ext <;> simp [expected,testSum] <;> ring

theorem observed_error {e : ℝ} {v : Channels} (hv : Survey a (layout D B z α T t) e v) :
    gap₁ v (expected T t) ≤ e := by
  rw [←signals_exact ht D B z α ha T]
  exact combine_noise (controlled_layout ht D B z α ha T) hv

omit ht ha in
theorem split_moment (t : ℝ) :
    (expected T t).1+(expected T t).2=4*lag a t*(Buried.powers T.points 1-T.points.length) := by
  have he : (fun p => rate p+partner p)=(fun p => 1*p+(-1)) := by
    funext p;unfold partner;ring
  rw [expected]
  simp only
  rw [←mul_add,←Buried.test_add,he,sum_affine T _ 1 (-1) (fun _ => rfl)]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.observe_append
#print axioms Kasumi.Fan.double_read
#print axioms Kasumi.Fan.controlled_layout
#print axioms Kasumi.Fan.signals_exact
#print axioms Kasumi.Fan.observed_error
#print axioms Kasumi.Fan.split_moment
