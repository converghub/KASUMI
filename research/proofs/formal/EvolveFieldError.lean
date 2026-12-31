import EvolveSeed
import EvolveThermalObserve

/-! A checkable uniform certificate for the selected branch. The
numerical amplitude and all three reconstructed energies may be supplied
independently. The initial error uses the prescribed seed. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

variable {p : State} {u z : Scalar} {δ ε η : ℝ} {x : X}

structure Approximate (u z : Scalar) (δ ε : ℝ) : Prop where
  init : ∀ x ∈ box, x 0 = 0 → |z x - u x| ≤ δ
  rate : ∀ x ∈ box, ∃ d : ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => z (line x s)) (d t) (Icc 0 1) t) ∧
    ∀ t ∈ Ico (0:ℝ) 1, |d t - 1| ≤ ε

theorem amplitude_bound (h : Schedule u) (hz : Approximate u z δ ε) (hx : x ∈ box) :
    |z x - (x 0 + u x)| ≤ δ + ε * x 0 := by
  obtain ⟨d,hd,hb⟩ := hz.rate x hx
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (hd t ht).sub (hasDerivAt_id' t).hasDerivWithinAt
  have ha := norm_image_sub_le_of_norm_deriv_le_segment' hg
    (C := ε) (fun t ht => by simpa [Real.norm_eq_abs] using hb t ht)
    (x 0) ⟨hx.1,hx.2.1⟩
  have hi := hz.init _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl
  rw [h.spatial] at hi
  rw [Real.norm_eq_abs, line_self] at ha
  rw [abs_le] at hi ha ⊢
  constructor <;> linarith

theorem square_error {a b e : ℝ} (h : |a - b| ≤ e) :
    |a^2 - b^2| ≤ e * (2 * |a| + e) := by
  rw [sq_sub_sq,mul_comm,abs_mul]
  have hs : |a+b| ≤ 2 * |a| + e := by
    rw [show a+b = a+a-(a-b) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) h)
  exact mul_le_mul h hs (abs_nonneg _) ((abs_nonneg _).trans h)

theorem direction_limit (i : Axis) : |direction i| ≤ 1 := by fin_cases i <;> norm_num [direction]

def envelope (z : Scalar) (δ ε η : ℝ) (x : X) :=
  η + beta x * ((δ + ε * x 0) * (2 * |z x| + (δ + ε * x 0)))

theorem energy_error (h : Schedule u) (hc : seedDense u) (hp : Seeded u p)
    (hz : Approximate u z δ ε) {e : Axis → Scalar}
    (hr : ∀ i, ∀ y ∈ box, |e i y - (base i + direction i * (beta y * (z y)^2))| ≤ η)
    (i : Axis) (hx : x ∈ box) :
    |e i x - (p.field () i).e x| ≤ envelope z δ ε η x := by
  rw [seeded_form hp hx,determined_seed h hc hp hx,forecast]
  refine (abs_sub_le _ (base i + direction i * (beta x * (z x)^2)) _).trans
    (add_le_add (hr i x hx) ?_)
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (beta_bounds hx).1]
  exact (mul_le_of_le_one_left (mul_nonneg (beta_bounds hx).1 (abs_nonneg _))
    (direction_limit i)).trans (mul_le_mul_of_nonneg_left
      (square_error (amplitude_bound h hz hx)) (beta_bounds hx).1)

theorem power_error (h : Schedule u) (hc : seedDense u) (hp : Seeded u p)
    (hz : Approximate u z δ ε) (i : Axis) (hx : x ∈ box) :
    |p.input () x i - direction i * (2 * beta x * z x)| ≤ 2 * beta x * (δ + ε * x 0) := by
  have e : (p.field () 0).e x - 1 = forecast u x := determined_seed h hc hp hx
  have hb := (beta_bounds hx).1
  rw [hp.closure x hx,exchange,e,forecast,← mul_assoc (beta x) (beta x),← sq,mul_comm (beta x ^ 2),
    ← mul_pow,Real.sqrt_sq (mul_nonneg (add_nonneg hx.1 (h.nonneg x hx)) hb)]
  rw [mul_comm (x 0 + u x), ← mul_assoc 2 (beta x), ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb), abs_sub_comm]
  exact (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hb)
    (abs_nonneg _)) (direction_limit i)).trans (mul_le_mul_of_nonneg_left
      (amplitude_bound h hz hx) (mul_nonneg (by norm_num) hb))

end Kasumi.Evolve
#print axioms Kasumi.Evolve.amplitude_bound
#print axioms Kasumi.Evolve.square_error
#print axioms Kasumi.Evolve.direction_limit
#print axioms Kasumi.Evolve.energy_error
#print axioms Kasumi.Evolve.power_error
