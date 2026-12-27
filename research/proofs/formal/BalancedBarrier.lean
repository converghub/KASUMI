import BalancedRows

/-! A differentiable convex penalty vanishing on the entire instrument range prevents artificial boundary extrema. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def margin (a : Range) := (a.lo-1)/2

theorem margin_pos (a : Range) : 0<margin a :=
  div_pos (sub_pos.mpr a.strong) two_pos

def ambient (a : Range) : Range :=
  ⟨a.lo-margin a,a.hi+margin a,by unfold margin; linarith only [a.strong],
   by linarith only [margin_pos a,a.valid]⟩

theorem inset (a : Range) : (ambient a).lo≤a.lo ∧ a.hi≤(ambient a).hi :=
  ⟨sub_le_self _ (margin_pos a).le,le_add_of_nonneg_right (margin_pos a).le⟩

def wall (a : Range) (p : ℝ) := max (a.lo-p) 0 ^ 2 + max (p-a.hi) 0 ^ 2
def reaction (a : Range) (p : ℝ) := 2*(max (p-a.hi) 0-max (a.lo-p) 0)

theorem reaction_mono (a : Range) : Monotone (reaction a) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub (max_le_max (sub_le_sub_right h _) le_rfl)
      (max_le_max (sub_le_sub_left h _) le_rfl)) (by norm_num)

theorem wall_regular (a : Range) : Regular (wall a) (reaction a) := by
  intro p
  have hc : Continuous (reaction a) := by unfold reaction;fun_prop
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt _ hc.continuousAt
  apply Eventually.of_forall
  intro x
  have hd := (hinge_smooth a.lo x (by decide : 2≤2)).add (moving x a.hi (by decide : 2≤2))
  change HasDerivAt (wall a) (reaction a x) x
  convert hd using 1
  simp only [hinge,reaction,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem wall_nonneg (a : Range) (p : ℝ) : 0≤wall a p := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem clear (hx : Admits a x) : wall a x=0 := by
  simp [wall,max_eq_right (sub_nonpos.mpr hx.1),max_eq_right (sub_nonpos.mpr hx.2)]

theorem wall_inside (hx : Admits (ambient a) x) (hw : wall a x<margin a^2) :
    x ∈ Ioo (ambient a).lo (ambient a).hi := by
  have hm := margin_pos a
  rcases hx.1.eq_or_lt with hl|hl
  · rw [←hl,wall,show a.lo-(ambient a).lo=margin a by simp [ambient],
      max_eq_left hm.le] at hw
    exact (not_lt_of_ge (le_add_of_nonneg_right (sq_nonneg _)) hw).elim
  rcases hx.2.eq_or_lt with hh|hh
  · rw [hh,wall,show (ambient a).hi-a.hi=margin a by simp [ambient],
      max_eq_left hm.le] at hw
    exact (not_lt_of_ge (le_add_of_nonneg_left (sq_nonneg _)) hw).elim
  exact ⟨hl,hh⟩

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.margin_pos
#print axioms Kasumi.Buried.Moment.Balanced.inset
#print axioms Kasumi.Buried.Moment.Balanced.reaction_mono
#print axioms Kasumi.Buried.Moment.Balanced.wall_regular
#print axioms Kasumi.Buried.Moment.Balanced.wall_nonneg
#print axioms Kasumi.Buried.Moment.Balanced.clear
#print axioms Kasumi.Buried.Moment.Balanced.wall_inside
