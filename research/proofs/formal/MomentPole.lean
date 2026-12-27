import MomentPairs

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def pole (i : ℕ) (p : ℝ) := (1/(p+3))^(i+1)

theorem pole_zero : pole 0=invPressure := by
  funext p
  simp [pole,invPressure]

theorem pole_diff (S T : Train a) : diff pole S T=inverse S-inverse T := by
  rw [diff,pole_zero]; rfl

theorem pole_value (hN : 2≤N) : extremum a N pole=splitRate a N := by
  rw [extremum,pole_diff]
  exact separated_sums a N (by omega)

theorem pole_regular (m : ℕ) {p : ℝ} (hp : 1<p) :
    HasStrictDerivAt (pole m) (-((m:ℝ)+1)*pole (m+1) p) p := by
  have ht := (hasStrictDerivAt_id p).add_const (3:ℝ)
  have hn : id p + 3 ≠ 0 := by simp only [id_eq]; linarith only [hp]
  have ha := (hasStrictDerivAt_inv hn).comp p ht
  have hb := (hasStrictDerivAt_pow (m+1) ((p+3)⁻¹)).comp p ha
  simp only [pole,one_div]
  simp only [Function.comp_def,id_eq,Nat.cast_succ,Nat.add_sub_cancel] at hb
  convert hb using 1
  · funext z; simp [pole]
  rw [pow_succ,pow_succ,←inv_pow]
  ring

theorem pole_chain (a : Range) (N : ℕ) : Chain a N pole :=
  fun i _ _ hp => pole_regular i (strong hp)

theorem pole_decreasing (m : ℕ) :
    StrictAntiOn (pole m) (Ioi 1) := by
  intro x hx y hy hxy
  have hu : 0<x+3 := by linarith only [show 1<x from hx]
  have hv : 0<y+3 := by linarith only [hu,hxy]
  exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt hu (add_lt_add_right hxy 3))
    (by positivity) (Nat.succ_ne_zero m)

theorem pole_anti (a : Range) (m : ℕ) :
    StrictAntiOn (pole m) (Ioo a.lo a.hi) :=
  (pole_decreasing m).mono (fun _ h => a.strong.trans h.1)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.pole_zero
#print axioms Kasumi.Buried.Moment.pole_diff
#print axioms Kasumi.Buried.Moment.pole_value
#print axioms Kasumi.Buried.Moment.pole_regular
#print axioms Kasumi.Buried.Moment.pole_chain
#print axioms Kasumi.Buried.Moment.pole_decreasing
#print axioms Kasumi.Buried.Moment.pole_anti
