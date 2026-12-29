import ImpactRelax

/-! Semidiscrete, exactly solved and stopped trajectories of the same
finite-volume operator. No cap on the initial amplitude or step size is
needed. Only the stopped path must respect its stated amplitude bound. -/
noncomputable section
namespace Kasumi.Impact.Relax
open CompareFV FaceHeat Set

variable {u a b h : ℝ} {w : ℕ → ℝ} {N : ℕ}

theorem initial_decay (u a : ℝ) : decay u a a = u := by simp [decay]

theorem decay_pos (hu : 0 < u) (a s : ℝ) : 0 < decay u a s :=
  mul_pos hu (Real.exp_pos _)

theorem decay_bound (hu : 0 < u) {s : ℝ} (hs : a ≤ s) : |decay u a s| ≤ u := by
  rw [abs_of_pos (decay_pos hu _ _)]
  exact mul_le_of_le_one_right hu.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hs))

theorem dynamics (u a s : ℝ) : OpenFV.At (curve u a) flux closed s := by
  refine ⟨fun _ _ => zero_lt_one,fun e => Empty.elim e,resistance,exchange,
    fun c i => ?_,fun c i j => ?_,fun c i => ?_⟩
  · rw [no_mass]
    exact hasDerivAt_const _ _
  · have hd := ((((hasDerivAt_id' s).const_sub a).exp.const_mul u).const_mul (orient i))
    simp only [curve,acceleration]
    simpa only [decay,state,one_mul,mul_one,mul_neg] using hd
  rw [curve,no_energy]
  exact hasDerivAt_const _ _

theorem continuous (hu : 0 < u) (a b : ℝ) : Semi gas scheme (curve u a) a b := by
  refine ⟨fun _ hs => physical (decay_bound hu hs.1),fun s _ => dynamics u a s,?_⟩
  simp only [curve,input]
  apply Continuous.intervalIntegrable
  unfold decay
  fun_prop

theorem semidiscrete (hu : 0 < u) (hab : a ≤ b) :
    semivalue scheme (curve u a) a b = u^2 - decay u a b ^ 2 := by
  rw [continuous_time hab (continuous hu a b),curve,curve,energy,energy,initial_decay]
  ring

theorem start_grid (a h : ℝ) : grid a h 0 = a := by simp [grid]

theorem step_size (a h : ℝ) (i : ℕ) : dt (grid a h) i = h := by
  simp [dt,grid]
  ring

theorem increasing (a : ℝ) (hh : 0 < h) (i : ℕ) : grid a h i < grid a h (i+1) := by
  exact sub_pos.mp (show 0 < dt (grid a h) i by rwa [step_size])

theorem grid_order (a : ℝ) (hh : 0 < h) (n : ℕ) : a ≤ grid a h n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)

theorem initial_be (u h : ℝ) : be u h 0 = u := by simp [be]

theorem be_pos (hu : 0 < u) (hh : 0 < h) (i : ℕ) : 0 < be u h i := by
  unfold be
  positivity

theorem admissible_be (hu : 0 < u) (hh : 0 < h) (n : ℕ) :
    Admissible u (be u h) n := by
  refine ⟨initial_be u h,fun i _ => ?_⟩
  rw [abs_of_pos (be_pos hu hh i)]
  exact div_le_self hu.le (one_le_pow₀ (le_add_of_nonneg_right hh.le))

theorem be_update (u h : ℝ) (i : ℕ) : be u h (i+1) = be u h i / (1+h) := by
  simp only [be,pow_succ,div_eq_mul_inv,mul_inv,mul_assoc]

theorem be_resolves (u : ℝ) (hh : 0 < h) (i : ℕ) :
    residual h (be u h i) (be u h (i+1)) = 0 := by
  rw [residual,be_update,mul_div_cancel₀ _ (by positivity : 1+h ≠ 0),sub_self]

theorem path (a h : ℝ) (hw : Admissible u w N) :
    Path gas scheme (grid a h) (track u w) N :=
  ⟨fun i hi => physical (hw.2 i hi),fun _ _ e => Empty.elim e,
    fun _ _ => resistance,fun _ _ => exchange⟩

theorem complete (u a : ℝ) (hh : 0 < h) (n : ℕ) :
    Exact scheme (grid a h) (track u (be u h)) n := by
  intro i _
  rw [step_size]
  exact (exact_iff _ _ _ _).mpr (be_resolves u hh i)

theorem trial (a : ℝ) (hu : 0 < u) (hh : 0 < h) (hw : Admissible u w N) :
    Trial gas scheme (curve u a) (grid a h) (track u (be u h)) (track u w)
      N a (grid a h N) := by
  refine ⟨⟨start_grid a h,rfl,fun i _ => increasing a hh i⟩,?_,
    continuous hu _ _,path _ _ (admissible_be hu hh _),complete u a hh _,path _ _ hw⟩
  simp only [track,curve,hw.1,initial_be,initial_decay,and_self]

theorem increment_eq (hw : Admissible u w N) :
    increment (track u w) N = u^2 - (w N)^2 := by
  rw [increment,track,track,energy,energy,hw.1]
  ring

theorem defect_eq (a h u : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    defect scheme (grid a h) (track u w) n =
      ∑ i ∈ Finset.range n, -2*w (i+1)*residual h (w i) (w (i+1)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step_size]
  exact step_work _ _ _ _

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.initial_decay
#print axioms Kasumi.Impact.Relax.decay_pos
#print axioms Kasumi.Impact.Relax.decay_bound
#print axioms Kasumi.Impact.Relax.dynamics
#print axioms Kasumi.Impact.Relax.continuous
#print axioms Kasumi.Impact.Relax.semidiscrete
#print axioms Kasumi.Impact.Relax.start_grid
#print axioms Kasumi.Impact.Relax.step_size
#print axioms Kasumi.Impact.Relax.increasing
#print axioms Kasumi.Impact.Relax.grid_order
#print axioms Kasumi.Impact.Relax.initial_be
#print axioms Kasumi.Impact.Relax.be_pos
#print axioms Kasumi.Impact.Relax.admissible_be
#print axioms Kasumi.Impact.Relax.be_update
#print axioms Kasumi.Impact.Relax.be_resolves
#print axioms Kasumi.Impact.Relax.path
#print axioms Kasumi.Impact.Relax.complete
#print axioms Kasumi.Impact.Relax.trial
#print axioms Kasumi.Impact.Relax.increment_eq
#print axioms Kasumi.Impact.Relax.defect_eq
