import ConditionMeasured

/-! The solver can accept only the exact prefix. The auxiliary Nth-order reading is then widened enough that it never excludes a single compatible train. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)

def oversize (o : Data) :=
  2*waitTime o*o.n*((o.hi+3)^o.n+|newtonRow o o.n|)

def plain (o : Data) : Data := {o with ε := oversize o}

def MeasuredPrefix (o : Data) (P : List Device) (A : Train a) :=
  A.points.length=o.n ∧ Agrees D g y₀ α A o.s o.n (realRow o.raw) ∧
    ∀ f ∈ P, Match A f

theorem plain_basis (h : Basis o a) : Basis (plain o) a := ⟨⟨h.model.1,h.model.2⟩,h.length,h.sample,h.count⟩

theorem wide_measure (h : Basis o a) (hl : A.points.length=o.n)
    (hs : Agrees D g y₀ α A o.s o.n (realRow o.raw)) :
    FitsScan D g y₀ α A (plain o).n (plain o).s (plain o).ε (realRow (plain o).raw) := by
  have hn := h.length
  have hm : Buried.product A ∈ Set.Icc (floorP a o.n) (ceilingP a o.n) :=
    hl ▸ Hermite.interval A.points A.valid
  refine ⟨hl,hs,?_⟩
  change |Buried.scan D g y₀ α A o.s o.n-realRow o.raw o.n| ≤ (oversize o:ℝ)
  rw [distance D g y₀ α (by omega) h.sample hl hs,oversize]
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_abs,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
    lag_exact o h.model,coefficient_cast o h.model,h.model.2]
  refine mul_le_mul_of_nonneg_left ?_ (scale_pos (by omega : 0<o.n) h.sample).le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos ((floor_pos a o.n).trans_le hm.1)]
  exact add_le_add hm.2 le_rfl

theorem unrestricted (h : Basis o a) :
    Measured D g y₀ α (plain o) P A ↔ MeasuredPrefix D g y₀ α o P A :=
  ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h₁ =>
    ⟨wide_measure D g y₀ α h h₁.1 h₁.2.1,h₁.2.2⟩⟩

theorem trim_exact (l u c r : ℚ) (hl : 0<l) (hu : 0<u) (hr : 0<r) :
    let w := r*(u+|c|)/r
    (max l (c-w),min u (c+w))=(l,u) := by
  rw [mul_div_cancel_left₀ _ hr.ne']
  have h₁ : c-(u+|c|)≤l := by linarith only [hl,hu,le_abs_self c]
  have h₂ : u≤c+(u+|c|) := by linarith only [neg_le_abs c]
  exact Prod.ext (max_eq_left h₁) (min_eq_left h₂)

theorem plain_wait (o : Data) : waitTime (plain o)=waitTime o := rfl

theorem plain_read (o : Data) : readQ (plain o)=readQ o := by
  ext m
  induction m with
  | zero => rfl
  | succ m ih => rw [readQ,readQ,plain_wait,ih];rfl

theorem plain_newton (o : Data) : newtonRow (plain o)=newtonRow o := by
  unfold newtonRow powersQ
  rw [plain_read]
  rfl

theorem range_unchanged (h : Basis o a) :
    limitsQ (plain o)=((o.lo+3)^o.n,(o.hi+3)^o.n) := by
  have hh : 0<waitTime o := by
    have he := lag_pos a h.sample
    rw [←lag_exact o h.model] at he
    exact_mod_cast he
  have hn := h.length
  have hx : (1:ℚ)<o.lo := by exact_mod_cast h.model.1.symm ▸ a.strong
  have hl : (0:ℚ)<(o.lo+3)^o.n := by positivity
  have hv : o.lo≤o.hi := by exact_mod_cast (h.model.1.trans_le (a.valid.trans_eq h.model.2.symm))
  have hu : 0<(o.hi+3)^o.n := by have := hx.trans_le hv;positivity
  rw [limitsQ,plain_wait,plain_newton]
  exact trim_exact _ _ (newtonRow o o.n) (2*waitTime o*o.n) hl hu (by positivity)

end Kasumi.Condition
#print axioms Kasumi.Condition.plain_basis
#print axioms Kasumi.Condition.wide_measure
#print axioms Kasumi.Condition.unrestricted
#print axioms Kasumi.Condition.trim_exact
#print axioms Kasumi.Condition.plain_wait
#print axioms Kasumi.Condition.plain_read
#print axioms Kasumi.Condition.plain_newton
#print axioms Kasumi.Condition.range_unchanged
