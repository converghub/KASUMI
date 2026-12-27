import BuriedBudget

/-! Density and thermal coordinates of a four-unit translating control volume. The thermal coordinate d is the difference between an outer phase and the middle phase. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def density (a : Range) := (load a + 1)/2
def seed (a : Range) := 1/(load a + 1)
def kappa : ℝ := 128/17
def cold (a : Range) (α : ℝ) :=
  (2+4*window a+load a/2+1/6+α^2*load a^3/6)/(load a+1)
def spread (a : Range) := (seed a-seed a^2)/2
def mean (a : Range) (α z : ℝ) :=
  cold a α + spread a / 2 + (seed a^2-z^2)/4
def temp (a : Range) (α z d : ℝ) (i : I) := mean a α z + ((s i)^2-1/2)*d
def flow (D B z : ℝ) (i : I) : V → ℝ := ![D,B+s i*z,0]

theorem load_gt (a : Range) : 6 < load a := by
  unfold load Buried.guard
  linarith only [a.strong.trans_le a.valid]

theorem density_gt (a : Range) : 7/2 < density a := by
  unfold density
  linarith only [load_gt a]

theorem density_pos (a : Range) : 0 < density a := by
  linarith only [density_gt a]

theorem seed_bounds (a : Range) : 0 < seed a ∧ seed a < 1/7 := by
  have hv := load_gt a
  have hp : 0 < load a+1 := by linarith
  exact ⟨div_pos one_pos hp,(div_lt_iff₀ hp).mpr (by linarith)⟩

theorem seed_mass (a : Range) : (load a+1)*seed a=1 :=
  mul_div_cancel₀ _ (by linarith only [load_gt a])

theorem seed_reciprocal (a : Range) : 2*density a*seed a=1 := by
  unfold density
  linarith only [seed_mass a]

theorem scaled_cold (a : Range) (α : ℝ) :
    (load a+1)*cold a α = 2+4*window a+load a/2+1/6+α^2*load a^3/6 :=
  mul_div_cancel₀ _ (by linarith only [load_gt a])

theorem cold_gt (a : Range) (α : ℝ) : 1/2 < cold a α := by
  have hv : 0 < load a := by linarith only [load_gt a]
  apply (lt_div_iff₀ (by positivity : 0 < load a+1)).mpr
  linarith only [window_pos a, mul_nonneg (sq_nonneg α) (pow_nonneg hv.le 3)]

theorem kappa_bounds : 7 < kappa ∧ kappa < 8 := by norm_num [kappa]

theorem kappa_pos : 0 < kappa := by norm_num [kappa]

theorem plateau {a : Range} {z : ℝ} (hz : 0 ≤ z) (hx : z ≤ seed a) : coeff z = kappa := by
  have hs := hx.trans (seed_bounds a).2.le
  have he : z^2 ≤ 1/2 := by nlinarith
  rw [coeff,clip,max_eq_left (min_le_of_right_le he)]
  norm_num [kappa]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.load_gt
#print axioms Kasumi.BuriedFV.density_gt
#print axioms Kasumi.BuriedFV.density_pos
#print axioms Kasumi.BuriedFV.seed_bounds
#print axioms Kasumi.BuriedFV.seed_mass
#print axioms Kasumi.BuriedFV.seed_reciprocal
#print axioms Kasumi.BuriedFV.scaled_cold
#print axioms Kasumi.BuriedFV.cold_gt
#print axioms Kasumi.BuriedFV.kappa_bounds
#print axioms Kasumi.BuriedFV.kappa_pos
#print axioms Kasumi.BuriedFV.plateau
