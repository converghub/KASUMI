import bath_ode

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release

def grad1 (y : ℝ) := 16*y-48*y^2+32*y^3
def grad2 (y : ℝ) := 16-96*y+96*y^2
def grad3 (y : ℝ) := -96+192*y
def momentC (k : ℝ → ℝ) := decayInt k (memoryB k)
def momentE (k : ℝ → ℝ) := decayInt (fun _ => 0) (momentC k)
def travelling (k : ℝ → ℝ) (a t y : ℝ) :=
  pulse y - a*lag k t*grad1 y + memoryB k t*grad2 y -
    a*momentC k t*grad3 y + momentE k t*192

variable {k : ℝ → ℝ}

theorem jet_deriv (y : ℝ) :
    HasDerivAt pulse (grad1 y) y ∧ HasDerivAt grad1 (grad2 y) y ∧
    HasDerivAt grad2 (grad3 y) y ∧ HasDerivAt grad3 192 y := by
  have h := hasDerivAt_id' y
  refine ⟨?_,?_,?_,?_⟩
  · convert ((h.pow 2).const_mul 8).mul ((h.const_sub 1).pow 2) using 1
    unfold grad1
    ring
  · convert ((h.const_mul 16).sub ((h.pow 2).const_mul 48)).add
      ((h.pow 3).const_mul 32) using 1
    unfold grad2
    ring
  · convert ((h.const_mul 96).const_sub 16).add ((h.pow 2).const_mul 96) using 1
    unfold grad3
    ring
  · convert (h.const_mul 192).const_add (-96) using 1
    ring

theorem b_cont (hk : Continuous k) : Continuous (memoryB k) :=
  continuous_iff_continuousAt.mpr fun t => (memoryB_deriv hk t).continuousAt

theorem momentC_deriv (hk : Continuous k) (t : ℝ) :
    HasDerivAt (momentC k) (memoryB k t - 2*k t*momentC k t) t :=
  decayInt_deriv hk (b_cont hk) t

theorem momentE_deriv (hk : Continuous k) (t : ℝ) :
    HasDerivAt (momentE k) (momentC k t) t := by
  have hc : Continuous (momentC k) :=
    continuous_iff_continuousAt.mpr fun s => (momentC_deriv hk s).continuousAt
  simpa using decayInt_deriv (k := fun _ => 0) continuous_const hc t

theorem travelling_cont (hk : Continuous k) (a : ℝ) : Cts (travelling k a) := by
  have hd := lag_cont hk
  have hc : Continuous (momentC k) :=
    continuous_iff_continuousAt.mpr fun s => (momentC_deriv hk s).continuousAt
  have he : Continuous (momentE k) :=
    continuous_iff_continuousAt.mpr fun s => (momentE_deriv hk s).continuousAt
  have hb := b_cont hk
  unfold Cts Function.uncurry travelling pulse grad1 grad2 grad3
  fun_prop

theorem travelling_zero (k : ℝ → ℝ) (a y : ℝ) : travelling k a 0 y = pulse y := by
  simp [travelling,lag,memoryB,momentC,momentE,decayInt_zero]

theorem travelling_path (hk : Continuous k) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (y t : ℝ) : HasDerivAt (fun s => travelling k a s (y+a*s))
      (k t * (travelling k (-a) t (y+a*t)-travelling k a t (y+a*t))) t := by
  have hw : HasDerivAt (fun s : ℝ => y+a*s) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).const_add y
  obtain ⟨h0,h1,h2,h3⟩ := jet_deriv (y+a*t)
  have hd := (lag_deriv hk t).const_mul a
  have hb := memoryB_deriv hk t
  have hc := (momentC_deriv hk t).const_mul a
  have he := (momentE_deriv hk t).mul_const 192
  convert ((((h0.comp t hw).sub (hd.mul (h1.comp t hw))).add
    (hb.mul (h2.comp t hw))).sub (hc.mul (h3.comp t hw))).add he using 1
  simp only [Function.comp_apply,travelling]
  rcases ha with rfl|rfl <;> ring

theorem travelling_average (k : ℝ → ℝ) (t y : ℝ) :
    speed (travelling k 1 t y) (travelling k (-1) t y) =
      pulse y + memoryB k t*grad2 y + momentE k t*192 := by
  unfold travelling speed
  ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.jet_deriv
#print axioms Kasumi.Bath.b_cont
#print axioms Kasumi.Bath.momentC_deriv
#print axioms Kasumi.Bath.momentE_deriv
#print axioms Kasumi.Bath.travelling_cont
#print axioms Kasumi.Bath.travelling_zero
#print axioms Kasumi.Bath.travelling_path
#print axioms Kasumi.Bath.travelling_average
