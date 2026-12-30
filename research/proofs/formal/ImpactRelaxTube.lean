import ImpactRelaxLine

/-! A one-path certificate. The local test compares a velocity increment
and a measured residual per unit time with the unit mass margin. It does
not use the exactly solved trajectory or the continuous solution. -/
noncomputable section
namespace Kasumi.Impact.Relax
open CompareFV FaceHeat FVTube DefectTube Real

def data (u a h : ℝ) (N : ℕ) (w : ℕ → ℝ) :=
  fromPath gas scheme (grid a h) N (track u w) (plan u)

def cost (b h x y : ℝ) := width b * (|y-x| + |residual h x y|/h)
def Controlled (h : ℝ) (w : ℕ → ℝ) (N : ℕ) :=
  ∀ i < N, cost (w N) h (w i) (w (i+1)) ≤ 1

variable {u a h x y b : ℝ} {N : ℕ} {w : ℕ → ℝ}

theorem cost_eq (u a h : ℝ) (N : ℕ) (w : ℕ → ℝ) (i : ℕ) :
    (data u a h N w).ρ i = cost (w N) h (w i) (w (i+1)) := by
  change 1*len (coords (state u (w N)).u (state u (w (i+1))) -
      coords (state u (w N)).u (state u (w i))) + 0*dt (grid a h) i +
      len (DefectTube.defect (coords (state u (w N)).u) (rhs scheme (state u (w N)).u)
        (grid a h (i+1)) (dt (grid a h) i) (state u (w i)) (state u (w (i+1)))) /
        dt (grid a h) i = _
  rw [step_size,coordinates,defect_vector,scale,scale,span_length,cost]
  ring

theorem algebraic_eq (u a h : ℝ) (N : ℕ) (w : ℕ → ℝ) (i : ℕ) :
    algebraicRadius scheme (grid a h) N (data u a h N w) (i+1) =
      (algebraicRadius scheme (grid a h) N (data u a h N w) i +
        |residual h (w i) (w (i+1))| * width (w N))/(1+h) := by
  rw [algebraicRadius,step_size]
  change (_ + len (DefectTube.defect (coords (state u (w N)).u)
    (rhs scheme (state u (w N)).u) (grid a h (i+1)) h
      (state u (w i)) (state u (w (i+1))))) / (1-h*(-1)) = _
  rw [defect_vector,scale,span_length,mul_neg_one,sub_neg_eq_add]

theorem cost_cap (hh : 0 < h) (hc : cost b h x y ≤ 1) :
    |residual h x y| * width b ≤ h := by
  have he : width b * (|residual h x y|/h) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (width_pos b).le).trans hc
  rw [←mul_div_assoc,div_le_one hh,mul_comm] at he
  exact he

theorem continuous_safe (u a : ℝ) (hh : 0 < h) (hc : Controlled h w N)
    (n : ℕ) (hn : n ≤ N) :
    continuousRadius (grid a h) (data u a h N w) n < 1 := by
  induction n with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [continuousRadius,step_size,cost_eq]
    change gronwallBound _ (-1) _ h < 1
    simp only [gronwallBound_of_K_ne_0 (by norm_num : (-1 : ℝ) ≠ 0),neg_one_mul]
    have p := mul_lt_mul_of_pos_right (ih (by omega)) (exp_pos (-h))
    have q := mul_le_mul_of_nonneg_right (hc i hn)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)))
    linarith only [p,q]

theorem algebraic_safe (u a : ℝ) (hh : 0 < h) (hc : Controlled h w N)
    (n : ℕ) (hn : n ≤ N) :
    algebraicRadius scheme (grid a h) N (data u a h N w) n < 1 := by
  induction n with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [algebraic_eq,div_lt_one (by positivity : 0 < 1+h)]
    exact add_lt_add_of_lt_of_le (ih (by omega)) (cost_cap hh (hc i hn))

theorem checked (u a : ℝ) (hh : 0 < h) (hc : Controlled h w N) :
    Checked gas scheme (grid a h) N (track u w) (plan u) := by
  refine ⟨?_,fun _ _ => zero_le_one,fun _ _ => le_rfl,
    fun _ _ => rate_bound _ _ _ _,fun _ _ s _ => stability _ _ s,?_,
    fun _ _ => le_rfl,continuous_safe u a hh hc N le_rfl,algebraic_safe u a hh hc N le_rfl⟩
  · intro i _ θ _
    exact ⟨_,mixed u (w i) (w (i+1)) θ⟩
  intro i _
  change 0 < 1 - dt (grid a h) i * (-1)
  rw [step_size,mul_neg_one,sub_neg_eq_add]
  positivity

theorem certified (a : ℝ) (hu : 0 < u) (hh : 0 < h) (hw : Admissible u w N)
    (hc : Controlled h w N) :
    |(w N)^2 - (decay u a (grid a h N))^2| ≤
      semiError (grid a h) N (data u a h N w) ∧
    |(w N)^2 - (be u h N)^2| ≤ beError scheme (grid a h) N (data u a h N w) := by
  have p := one_path (trial a hu hh hw) (checked u a hh hc)
    (fun _ _ => ⟨_,rfl⟩) (fun _ _ => ⟨_,rfl⟩)
  dsimp only [curve,track] at p
  simp only [energy,sub_sub_sub_cancel_left] at p
  exact p

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.cost_eq
#print axioms Kasumi.Impact.Relax.algebraic_eq
#print axioms Kasumi.Impact.Relax.cost_cap
#print axioms Kasumi.Impact.Relax.continuous_safe
#print axioms Kasumi.Impact.Relax.algebraic_safe
#print axioms Kasumi.Impact.Relax.checked
#print axioms Kasumi.Impact.Relax.certified
