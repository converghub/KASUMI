import Hybrid
import Pressure
import Threshold

noncomputable section
namespace Kasumi.Grid
open OrderLaw.Oracle (Reads)
variable {n w m k : ℕ} {x y ε ρ D : ℝ}

/-- Both a cap on the auxiliary face flux and an independent cap on
the magnitude of every actual cell residual. The term toll also charges
unread cells at the larger rate. -/
theorem capped_section_iff (hm : 0 < m) (hw : 2*m ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ ε) (hr : ε ≤ ρ) :
    Capped (mesh n w x y hx hy) (slab n w m) ε ρ k D ↔
    n*x ≤ D ∨ ∃ a b : ℕ, a < n ∧ b ≤ m ∧ a*x + b*y + toll ε ρ k (n*m-a*b) ≤ D := by
  rw [capped_iff he hr]
  have t := rectangle_reduce (n := n) hm hw hx hy
    (fun d p => p + toll ε ρ k d ≤ D)
    (fun hd hp h => (add_le_add hp (toll_mono he hr k hd)).trans h)
  simpa [toll] using t

/-- The target is evaluated on the *pressure correction* itself.
The bounds refer to a generating face field for the residual. -/
def PressureCan (G : Net (Cell n w) (Face n w)) (m : ℕ) (hmw : m < w)
    (c : Face n w → ℝ) (ε : ℝ) (k : ℕ) (D : ℝ) : Prop :=
  ∃ alg : (Cell n w → ℝ) → ℝ, Reads k alg ∧
    ∀ f z p, Report G (fun _ => ε) f z → div G (gradFlux G c p) = div G f →
      |(∑ i : Fin n, gradFlux G c p (Sum.inl (i, ⟨m-1, by omega⟩))) - alg z| ≤ D

/-- Every hidden input really is the right-hand side of a Neumann problem.
No bound is imposed on the individual pressure gradients. -/
theorem pressure_equiv (hm : 0 < m) (hmw : m < w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (c : Face n w → ℝ) (hc : ∀ e, 0 < c e) :
    PressureCan (mesh n w x y hx hy) m hmw c ε k D ↔
    Can (mesh n w x y hx hy) (slab n w m) (fun _ => ε) k D := by
  constructor
  · rintro ⟨alg,ha,h⟩
    refine ⟨alg,ha,fun f z hz => ?_⟩
    obtain ⟨p,hp⟩ := pressure_exists (mesh n w x y hx hy) c hc f
    rw [← hp, slab_flux hx hy hm hmw]
    exact h f z p hz hp
  · rintro ⟨alg,ha,h⟩
    refine ⟨alg,ha,fun f z p hz hp => ?_⟩
    rw [← slab_flux hx hy hm hmw, hp]
    exact h f z hz

/-- Exact Pareto test for pressure-flux recovery, with no assumptions
on the ratio of the positive conductances. -/
theorem pressure_profile (hm : 0 < m) (hw : 2*m ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (c : Face n w → ℝ) (hc : ∀ e, 0 < c e) (he : 0 ≤ ε) :
    PressureCan (mesh n w x y hx hy) m (by omega) c ε k D ↔ Profile n m k x y ε D :=
  (pressure_equiv hm (by omega) hx hy c hc).trans (section_iff hm hw hx hy he)

/-- In particular this statement refers to the sum of n actual
pressure-induced face fluxes across a section, not a surrogate norm. -/
theorem pressure_radius (hm : 0 < m) (hw : 2*m ≤ w) (hn : n ≤ 2*m)
    (c : Face n w → ℝ) (hc : ∀ e, 0 < c e) (k : ℕ) :
    IsLeast {D | PressureCan (unitGrid n w) m (by omega) c 0 k D}
      ((min n (corner (n*m-k)) : ℕ) : ℝ) := by
  simp only [unitGrid,pressure_equiv hm (show m < w by omega) zero_le_one zero_le_one c hc]
  exact radius hm hw hn k

theorem square_first (hm : 0 < m) (c : Face (2*m) (2*m) → ℝ) (hc : ∀ e, 0 < c e) :
    (∃ D : ℝ, D < ((2*m : ℕ) : ℝ) ∧
        PressureCan (unitGrid (2*m) (2*m)) m (by omega) c 0 k D) ↔ m*m + m ≤ k := by
  simp only [unitGrid,pressure_equiv hm (show m < 2*m by omega) zero_le_one zero_le_one c hc]
  refine (strict_improvement (k := k) hm le_rfl le_rfl (by omega)).trans ?_
  have h : (2*m-1)*(2*m-1) + 4*m = 4*(m*m) + 1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [show 2*j.succ-1 = 2*j+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring
  rw [Nat.mul_assoc]
  omega

theorem square_half (hm : 0 < m) (c : Face (2*m) (2*m) → ℝ) (hc : ∀ e, 0 < c e) :
    PressureCan (unitGrid (2*m) (2*m)) m (by omega) c 0 k (m:ℝ) ↔
      2*m*m - m*m/4 ≤ k :=
  (pressure_equiv hm (by omega) zero_le_one zero_le_one c hc).trans
    (tolerance_budget hm le_rfl le_rfl (by omega))

end Kasumi.Grid
#print axioms Kasumi.Grid.capped_section_iff
#print axioms Kasumi.Grid.pressure_equiv
#print axioms Kasumi.Grid.pressure_profile
#print axioms Kasumi.Grid.pressure_radius
#print axioms Kasumi.Grid.square_first
#print axioms Kasumi.Grid.square_half
