import ImpactCurve

/-! A scalar interface problem for arbitrary positive material parameters
and arbitrary finite incident amplitude. No root or bracket is postulated.
The equation is extended to a mathematical solid load curve. Admissibility
of the actual deformation is checked separately. -/
noncomputable section
namespace Kasumi.Impact
open Set

structure Incident where
  a : Fluid
  d : ℝ
  strong : 0 < d

variable (i : Incident) (b : Load) {x y : ℝ}

namespace Incident

def post := i.a.post i.d i.strong.le
def v := i.a.v i.d
def s := i.a.s i.d
def Z := i.a.Z i.d
def residual (x : ℝ) := i.post.curve (x - i.d) + b.v x - i.v
def high := max i.d (b.upper i.v)

theorem pos : 0 < i.v := i.a.v_pos i.strong
theorem faster : i.v < i.s := i.a.faster i.strong.le
theorem speed_pos : 0 < i.s := i.pos.trans i.faster
theorem Z_pos : 0 < i.Z := i.a.Z_pos i.strong.le
theorem Zv : i.Z*i.v = i.d := i.a.Zv i.strong.le

theorem effective : i.post.P = i.a.P + i.d := i.a.post_P i.strong.le

theorem domain (hx : 0 ≤ x) : -i.post.P < x - i.d := by
  rw [i.effective]
  linarith only [hx,i.a.P_pos]

theorem cont : ContinuousOn (i.residual b) (Ici 0) := by
  unfold residual
  exact ((i.post.curve_cont.comp (f := fun x => x - i.d)
    (by fun_prop) (fun _ hx => i.domain hx)).add b.cont).sub continuousOn_const

theorem strict : StrictMonoOn (i.residual b) (Ici 0) := by
  intro x hx y hy h
  exact sub_lt_sub_right (add_lt_add (i.post.curve_strict (i.domain hx) (i.domain hy)
    (sub_lt_sub_right h _)) (b.strict hx hy h)) _

theorem low_neg : i.residual b 0 < 0 := by
  have e := i.post.curve_strict (i.domain (le_refl 0)) (neg_neg_of_pos i.post.P_pos)
    (sub_neg.mpr i.strong)
  rw [i.post.curve_zero] at e
  rw [residual,b.zero]
  linarith only [e,i.pos]

theorem high_pos : 0 < i.high b := i.strong.trans_le (le_max_left _ _)

theorem high_nonneg : 0 ≤ i.residual b (i.high b) := by
  have h := b.strict.monotoneOn (b.upper_pos i.pos).le (i.high_pos b).le (le_max_right _ _)
  have e : 0 ≤ i.high b - i.d := sub_nonneg.mpr (le_max_left _ _)
  have f := i.post.curve_strict.monotoneOn (neg_neg_of_pos i.post.P_pos)
    (i.domain (i.high_pos b).le) e
  rw [i.post.curve_zero] at f
  rw [residual]
  linarith only [f,b.bracket i.pos,h]

theorem exists_unique :
    ∃! x, 0 ≤ x ∧ i.residual b x = 0 := by
  have hb := (i.high_pos b).le
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hb ((i.cont b).mono Icc_subset_Ici_self)
    (show (0:ℝ) ∈ Icc (i.residual b 0) (i.residual b (i.high b)) from
      ⟨(i.low_neg b).le,i.high_nonneg b⟩)
  exact ⟨x,⟨hx.1,h⟩,fun _ h' => (i.strict b).injOn h'.1 hx.1 (h'.2.trans h.symm)⟩

def star := Classical.choose (i.exists_unique b).exists

theorem star_eq : i.residual b (i.star b) = 0 :=
  (Classical.choose_spec (i.exists_unique b).exists).2

theorem star_pos : 0 < i.star b := by
  have h : 0 ≤ i.star b := (Classical.choose_spec (i.exists_unique b).exists).1
  refine h.lt_of_ne (fun h' => ?_)
  have e := i.star_eq b
  rw [←h'] at e
  exact (i.low_neg b).ne e

theorem compare_low (hx : 0 ≤ x) :
    x ≤ i.star b ↔ i.residual b x ≤ 0 := by
  have e := (i.strict b).le_iff_le hx (i.star_pos b).le
  rw [i.star_eq] at e
  exact e.symm

theorem compare_high (hx : 0 ≤ x) :
    i.star b ≤ x ↔ 0 ≤ i.residual b x := by
  have e := (i.strict b).le_iff_le (i.star_pos b).le hx
  rw [i.star_eq] at e
  exact e.symm

theorem bracket (hx : 0 ≤ x) (hy : 0 ≤ y) :
    i.star b ∈ Icc x y ↔ i.residual b x ≤ 0 ∧ 0 ≤ i.residual b y :=
  and_congr (i.compare_low b hx) (i.compare_high b hy)

theorem star_bound : i.star b ≤ i.high b :=
  (i.compare_high b (i.high_pos b).le).mpr (i.high_nonneg b)

theorem speed : b.v (i.star b) = i.v - i.post.curve (i.star b - i.d) := by
  have h := i.star_eq b
  unfold residual at h
  linarith only [h]

theorem reflect : i.d ≤ i.star b ↔ i.Z ≤ b.Z i.d := by
  rw [i.compare_low b i.strong.le,residual,sub_self,i.post.curve_zero,zero_add,sub_nonpos]
  change i.d / b.Z i.d ≤ i.d / i.Z ↔ _
  rw [div_le_div_iff₀ (b.Z_pos i.strong.le) i.Z_pos,mul_le_mul_iff_of_pos_left i.strong]

theorem release : i.star b ≤ i.d ↔ b.Z i.d ≤ i.Z := by
  rw [i.compare_high b i.strong.le,residual,sub_self,i.post.curve_zero,zero_add,sub_nonneg]
  change i.d / i.Z ≤ i.d / b.Z i.d ↔ _
  rw [div_le_div_iff₀ i.Z_pos (b.Z_pos i.strong.le),mul_le_mul_iff_of_pos_left i.strong]

theorem matched : i.star b = i.d ↔ b.Z i.d = i.Z :=
  ⟨fun h => le_antisymm ((i.release b).mp h.le) ((i.reflect b).mp h.ge),
   fun h => le_antisymm ((i.release b).mpr h.le) ((i.reflect b).mpr h.ge)⟩

end Incident

end Kasumi.Impact
#print axioms Kasumi.Impact.Incident.pos
#print axioms Kasumi.Impact.Incident.faster
#print axioms Kasumi.Impact.Incident.speed_pos
#print axioms Kasumi.Impact.Incident.Z_pos
#print axioms Kasumi.Impact.Incident.Zv
#print axioms Kasumi.Impact.Incident.effective
#print axioms Kasumi.Impact.Incident.domain
#print axioms Kasumi.Impact.Incident.cont
#print axioms Kasumi.Impact.Incident.strict
#print axioms Kasumi.Impact.Incident.low_neg
#print axioms Kasumi.Impact.Incident.high_pos
#print axioms Kasumi.Impact.Incident.high_nonneg
#print axioms Kasumi.Impact.Incident.exists_unique
#print axioms Kasumi.Impact.Incident.star_eq
#print axioms Kasumi.Impact.Incident.star_pos
#print axioms Kasumi.Impact.Incident.compare_low
#print axioms Kasumi.Impact.Incident.compare_high
#print axioms Kasumi.Impact.Incident.bracket
#print axioms Kasumi.Impact.Incident.star_bound
#print axioms Kasumi.Impact.Incident.speed
#print axioms Kasumi.Impact.Incident.reflect
#print axioms Kasumi.Impact.Incident.release
#print axioms Kasumi.Impact.Incident.matched
