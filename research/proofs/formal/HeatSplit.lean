import Physics

/-!
Thermodynamic bookkeeping for matched material labels. Express energy per
unit mass at a specified density. A quantity called shock excess here is
internal energy above isentropic compression at that density, not heat
supplied through the boundary. The entropy-error term has either sign.
-/
noncomputable section
namespace Kasumi.HeatSplit
open Jump Real
variable {a b : Gas} {γ D σ τ : ℝ}

def e (γ : ℝ) (s : Gas) := s.p/((γ-1)*s.ρ)

def lift (γ : ℝ) (a : Gas) (σ ρ : ℝ) :=
  exp (a.s γ + σ + γ * log ρ) / ((γ-1)*ρ)

def reversible (γ : ℝ) (a b : Gas) := lift γ a 0 b.ρ - e γ a
def physical (γ : ℝ) (a b : Gas) (σ : ℝ) := lift γ a σ b.ρ - lift γ a 0 b.ρ
def densityError (γ : ℝ) (a b n : Gas) (σ : ℝ) :=
  lift γ a σ n.ρ - lift γ a σ b.ρ
def numerical (γ : ℝ) (a n : Gas) (σ : ℝ) := e γ n - lift γ a σ n.ρ

theorem state (γ : ℝ) (a b : Gas) :
    lift γ a (b.s γ - a.s γ) b.ρ = e γ b := by
  rw [lift, add_sub_cancel, Gas.s, sub_add_cancel, exp_log b.pressure, e]

theorem at_density (hg : 1 < γ) (a : Gas) {ρ : ℝ} (hr : 0 < ρ) :
    lift γ a σ ρ < lift γ a τ ρ ↔ σ < τ := by
  unfold lift
  rw [div_lt_div_iff_of_pos_right (mul_pos (sub_pos.mpr hg) hr),Real.exp_lt_exp,
    add_lt_add_iff_right,add_lt_add_iff_left]

theorem positive (hg : 1 < γ) (a b : Gas) :
    0 < physical γ a b σ ↔ 0 < σ := by
  rw [physical,sub_pos,at_density hg a b.density]

theorem sign (hg : 1 < γ) (a n : Gas) :
    (0 < numerical γ a n σ ↔ σ < n.s γ - a.s γ) ∧
    (numerical γ a n σ < 0 ↔ n.s γ - a.s γ < σ) ∧
    (numerical γ a n σ = 0 ↔ n.s γ - a.s γ = σ) := by
  rw [numerical,← state γ a n,sub_pos,sub_neg,sub_eq_zero,
      at_density hg a n.density,at_density hg a n.density]
  exact ⟨Iff.rfl,Iff.rfl,(show StrictMono (fun t => lift γ a t n.ρ) from
    fun _ _ h => (at_density hg a n.density).mpr h).injective.eq_iff⟩

theorem split (γ : ℝ) (a b n : Gas) (σ : ℝ) (hs : b.s γ - a.s γ = σ) :
    e γ n - e γ a =
      reversible γ a b + physical γ a b σ + densityError γ a b n σ + numerical γ a n σ ∧
    reversible γ a b + physical γ a b σ = e γ b - e γ a ∧
    densityError γ a b n σ + numerical γ a n σ = e γ n - e γ b := by
  rw [← hs]
  unfold reversible physical densityError numerical
  rw [state]
  constructor
  · ring
  constructor <;> ring

theorem shock_split (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) (n : Gas) :
    let σ := entropy γ (press γ (a.mn2 γ D))
    0 < physical γ a b σ ∧ numerical γ a b σ = 0 ∧
    e γ n - e γ a =
      reversible γ a b + physical γ a b σ + densityError γ a b n σ + numerical γ a n σ ∧
    (0 < numerical γ a n σ ↔ σ < n.s γ - a.s γ) := by
  intro σ
  have he : b.s γ - a.s γ = σ := (Physics.exact hg h hp).1
  refine ⟨(positive hg a b).mpr ?_,(sign hg a b).2.2.mpr he,
     (split γ a b n σ he).1,(sign hg a n).1⟩
  rw [←he,Physics.shock hg h hp]
  exact ShockEntropy.positive hg ((one_lt_div a.pressure).mpr hp)

/-- The sign of the excess can be tested without a logarithm. -/
theorem pressure_test (hg : 1 < γ) (a n : Gas) :
    0 < numerical γ a n σ ↔ a.p * (n.ρ/a.ρ)^γ * exp σ < n.p := by
  have he : exp (a.s γ + σ + γ * log n.ρ) = a.p * (n.ρ/a.ρ)^γ * exp σ := by
    rw [Gas.s,Real.rpow_def_of_pos (div_pos n.density a.density),
        log_div n.density.ne' a.density.ne']
    rw [show log a.p - γ*log a.ρ + σ + γ*log n.ρ =
      (log a.p + (log n.ρ-log a.ρ)*γ)+σ by ring,exp_add,exp_add,exp_log a.pressure]
  rw [numerical,sub_pos,lift,he,e,div_lt_div_iff_of_pos_right
    (mul_pos (sub_pos.mpr hg) n.density)]

/-- Independent pressure-ratio brackets give a certificate for the
signed entropy-related energy error at the computed density. -/
theorem interval (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p)
    {l r : ℝ} (hl : 1 ≤ l) (hl' : l ≤ b.p/a.p) (hr' : b.p/a.p ≤ r) (n : Gas) :
    numerical γ a n (entropy γ r) ≤ numerical γ a n (b.s γ - a.s γ) ∧
    numerical γ a n (b.s γ - a.s γ) ≤ numerical γ a n (entropy γ l) := by
  have mono {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
      numerical γ a n (entropy γ y) ≤ numerical γ a n (entropy γ x) := by
    unfold numerical
    refine sub_le_sub_left ?_ _
    rcases hy.eq_or_lt with hh|hh
    · rw [hh]
    exact ((at_density hg a n.density).mpr (ShockEntropy.strict hg hx hh)).le
  rw [Physics.shock hg h hp]
  exact ⟨mono (hl.trans hl') hr',mono hl hl'⟩

end Kasumi.HeatSplit
#print axioms Kasumi.HeatSplit.state
#print axioms Kasumi.HeatSplit.at_density
#print axioms Kasumi.HeatSplit.positive
#print axioms Kasumi.HeatSplit.sign
#print axioms Kasumi.HeatSplit.split
#print axioms Kasumi.HeatSplit.shock_split
#print axioms Kasumi.HeatSplit.pressure_test
#print axioms Kasumi.HeatSplit.interval
