import MomentCharacterization
import MomentSlope

/-! Adding an arbitrarily small reciprocal turns weak shape inequalities into strict inequalities. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

structure Shape (l : ℝ) (N : ℕ) (D : Jet) : Prop where
  regular : ∀ i, i+1<N → ∀ x, l≤x →
    HasStrictDerivAt (D i) (-((i:ℝ)+1)*D (i+1) x) x
  anti : AntitoneOn (D (N-1)) (Ioi l)
  curved : ∀ x y z, l<x → x<y → y<z →
      (z-x)*D (N-1) y ≤ (z-y)*D (N-1) x+(y-x)*D (N-1) z
  decay : ∃ c : ℝ, 0≤c ∧ AntitoneOn (join pole D c (-1) (N-1)) (Ioi l)

variable {l e : ℝ}
theorem perturbed (hl : 1<l) (h : Shape l N D) (he : 0<e) :
    Curve l N (join D pole 1 e) := by
  constructor
  · intro i hi x hx
    have hv := (h.regular i hi x hx).add ((pole_regular i (hl.trans_le hx)).const_mul e)
    simp only [join,one_mul]
    convert hv using 1
    · funext u; simp [join]
    ring
  · intro x hx y hy hxy
    have ht := pole_decreasing (N-1) (hl.trans hx) (hl.trans hy) hxy
    simp only [join,one_mul]
    exact add_lt_add_of_le_of_lt (h.anti hx hy hxy.le) (mul_lt_mul_of_pos_left ht he)
  · intro x y z hx hy hz
    simp only [join,one_mul]
    linear_combination (h.curved x y z hx hy hz) +
      e*(pole_curved (N-1) (hl.trans hx) hy hz)
  obtain ⟨c,hc,hd⟩ := h.decay
  refine ⟨c+e+1,by positivity,?_⟩
  intro x hx y hy hxy
  have ht := pole_decreasing (N-1) (hl.trans hx) (hl.trans hy) hxy
  have hv := hd hx hy hxy.le
  simp only [join] at hv ⊢
  linarith only [ht,hv]

theorem classic (a : Range) (N : ℕ) : Curve a.lo N pole := by
  refine ⟨fun k _ _ hx => pole_regular k (a.strong.trans_le hx),
    (pole_decreasing _).mono (fun _ hx => a.strong.trans hx),
    fun _ _ _ hx hy hz => pole_curved _ (a.strong.trans hx) hy hz,2,by norm_num,?_⟩
  intro x hx y hy hxy
  have hv := pole_decreasing (N-1) (a.strong.trans hx) (a.strong.trans hy) hxy
  simp only [join]
  linarith only [hv]

theorem drop_eps {u v : ℝ} (h : ∀ e : ℝ, 0<e → u ≤ e*v) : u≤0 := by
  by_contra! hu
  have hv := h 1 one_pos
  have hv' : 0<v := by linarith only [hu,hv]
  have hh := h (u/2/v) (by positivity)
  rw [div_mul_cancel₀ _ hv'.ne'] at hh
  linarith only [hu,hh]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.perturbed
#print axioms Kasumi.Buried.Moment.classic
#print axioms Kasumi.Buried.Moment.drop_eps
