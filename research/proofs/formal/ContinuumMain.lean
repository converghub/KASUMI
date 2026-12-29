import ContinuumEstimate
import ContinuumRegular

/-! Complete fifteen-equation Cauchy examples with active coupling. -/
noncomputable section
namespace Kasumi.Continuum
open EulerRay Finset SlipClock ContinuumSelect

structure Evolution (g : Medium) (K : Closure) (M : ℝ) (u : Field) : Prop where
  pointwise : Solves g K u
  distributional : Weak g K u
  initialMach : mach g (u 0 0) = M
  rotation : ∀ t i, curlZ u t 0 i = 3
  trace : ∀ x i, RegularAt (fun y => u y.1 y.2) (0,x) i
  dissipates : ∀ t, 0 ≤ t → ∀ x, 0 < ∑ i, entropyDiv g u t x i
  friction : ∀ t, 0 ≤ t → ∀ x, 0 < heatRate g K (u t x)
  exchange : ∀ t, 0 ≤ t → ∀ x, 0 < PhaseDrag.lap exchangeLaw (temp g (u t x)) 0
  thermal : ∀ t, 0 ≤ t → ∀ x,
    totalU g (u t x) - totalU g (u 0 x) = heat g K u t x

variable {g : Medium} {M : ℝ}

theorem evolution (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M) {K : Closure}
    (hk : Continuous (fun p : ℝ × ℝ => K p.1 p.2)) {w : ℝ → ℝ} (hm : Mode K w) :
    Evolution g K M (solution g M w) := by
  refine ⟨solves hc (shear _) hm,distributional hc M hm hk,all_mach g hM hm.initial,
    fun t i => spin _ _ _ _ i,fun x i => regular g M hm le_rfl i,
    fun _ ht x => strict_second_law hc (shear _) hm ht x,?_,?_,
    fun _ ht x => increment hc _ hk hm ht x⟩
  · intro t ht x
    unfold solution
    rw [rate_eq hc (shear _) hm ht x]
    have hw := hm.positive t ht
    have ha := one_pos.trans_le (hm.lower (d t) (w t))
    positivity
  intro t ht x
  have hp := thermal_pos (d_pos t) (d_le t ht) (hm.positive t ht) (hm.bounded t ht)
  unfold solution flow
  rw [temperatures hc _ _ _ _ hp,thermal_flux]
  change 0 < 1*1*d t
  simpa using d_pos t

/-- An arbitrary waiting time. The past even agrees in the complete
phase fields. Future observations are restricted to the stated monitor. -/
theorem nonunique (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ u v : Field, Evolution g gain M u ∧ Evolution g gain M v ∧
      (∀ t, t ≤ τ → u t = v t) ∧ input g u = input g v ∧
      (∀ t, τ < t → ∀ x, heat g gain u t x < heat g gain v t x) ∧ u ≠ v := by
  have a := clock_mode zero_le_one
  have b := clock_mode (d_le τ hτ)
  refine ⟨solution g M (slip 0),solution g M (slip (d τ)),
    evolution hc hM gain_cont a,evolution hc hM gain_cont b,
    fun t ht => (same_past g M ht).symm,input_eq g M a b,
    fun _ ht x => separate hc M hτ ht x,?_⟩
  intro he
  have hm := separate hc M hτ (lt_add_one τ) 0
  rw [he] at hm
  exact lt_irrefl _ hm

theorem all_mach_gap (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M) :
    ∃ u v : Field, Evolution g gain M u ∧ Evolution g gain M v ∧
      u 0 = v 0 ∧ input g u = input g v ∧
      (∀ x, heat g gain u when x = 3/2 ∧ heat g gain v when x = 42/25) ∧
      ∀ x r, (∃ A, Valid g M x A r) ↔ 9/100 ≤ r := by
  have a := clock_mode zero_le_one
  have b := clock_mode (c:=1) le_rfl
  have he := input_eq g M a b
  exact ⟨_,_,evolution hc hM gain_cont a,evolution hc hM gain_cont b,
    congrArg Prod.fst he,he,endpoints hc M,minimax hc M⟩

theorem regularizations (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M) {ε : ℝ} (he : 0 < ε) :
    Evolution g (slow ε) M (solution g M d) ∧
    Evolution g (fast ε) M (solution g M (branch ε)) ∧
    input g (solution g M d) = input g (solution g M (branch ε)) ∧
    ∀ x, 9/50 ≤ heat g (fast ε) (solution g M (branch ε)) when x -
      heat g (slow ε) (solution g M d) when x := by
  exact ⟨evolution hc hM (by unfold slow; fun_prop) (slow_mode he),
    evolution hc hM (by unfold fast; fun_prop) (fast_mode he),
    input_eq g M (slow_mode he) (fast_mode he),fun x => (selection hc M x he).2.2.2⟩

/-- The singularity lies at a nonzero slip and a nonzero temperature gap. -/
theorem no_local_lipschitz (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ x : ℝ, 1 < x ∧ x < 1 + r ∧ C * |x-1| < |gain x 1 - gain 1 1| := by
  let y := min (Real.sqrt r / 2) (1/(C+1))
  have hy : 0 < y := lt_min (by positivity) (by positivity)
  have ha : y^2 < r := by
    have hb : y ≤ Real.sqrt r / 2 := min_le_left _ _
    nlinarith [Real.sq_sqrt hr.le]
  have hb : y*(C+1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right _ _)
  refine ⟨1+y^2,by nlinarith,by linarith,?_⟩
  simp only [gain,add_sub_cancel_left,sub_self,one_mul,abs_zero,Real.sqrt_zero,
    mul_zero,add_zero,abs_of_nonneg (sq_nonneg y),Real.sqrt_sq hy.le]
  rw [abs_of_pos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb hy.le]

end Kasumi.Continuum
#print axioms Kasumi.Continuum.evolution
#print axioms Kasumi.Continuum.nonunique
#print axioms Kasumi.Continuum.all_mach_gap
#print axioms Kasumi.Continuum.regularizations
#print axioms Kasumi.Continuum.no_local_lipschitz
