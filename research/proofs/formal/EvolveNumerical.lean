import EvolveModulus

/-! An explicit space-time reconstruction with two independently
variable defects. Its uniform error bound is attained. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

def trial (u : Scalar) (b c : ℝ) (x : X) :=
  u x + x 0 + beta x * (b + c * x 0)

def reconstructed (z : Scalar) (i : Axis) (x : X) :=
  base i + direction i * (beta x * (z x)^2)

variable {u : Scalar} {p : State} {x : X} {δ ε : ℝ}

theorem trial_residual (h : Schedule u) (b c : ℝ) : Approximate u (trial u b c) |b| |c| where
  init y hy ht := by
    simpa [trial,ht,abs_mul,abs_of_nonneg (beta_bounds hy).1] using
      mul_le_of_le_one_left (abs_nonneg b) (beta_bounds hy).2
  rate y hy := by
    refine ⟨fun _ => 1 + beta y * c, ?_, ?_⟩
    · intro t _
      have d := ((hasDerivAt_id' t).const_add (u y)).add
        ((((hasDerivAt_id' t).const_mul c).const_add b).const_mul (beta y))
      simpa [trial,h.spatial,beta_line,show ∀ s, line y s 0 = s from fun _ => rfl] using
        d.hasDerivWithinAt (s := Icc 0 1)
    · intro t _
      simpa [abs_mul,abs_of_nonneg (beta_bounds hy).1] using
        mul_le_of_le_one_left (abs_nonneg c) (beta_bounds hy).2

theorem uniform_energy (h : Schedule u) (hs : ∀ x ∈ box, u x ≤ 1/2)
    (hc : seedDense u) (hp : Seeded u p) {z : Scalar} (hz : Approximate u z δ ε)
    (he : 0 ≤ ε) (i : Axis) (hx : x ∈ box) :
    |reconstructed z i x - (p.field () i).e x| ≤ (δ+ε) * (3 + (δ+ε)) := by
  have hd := (amplitude_bound h hz hx).trans (add_le_add (le_refl δ)
    (mul_le_of_le_one_right he hx.2.1))
  rw [abs_sub_comm] at hd
  have hb := square_error hd
  rw [abs_of_nonneg (add_nonneg hx.1 (h.nonneg x hx)),abs_sub_comm] at hb
  rw [seeded_form hp hx,determined_seed h hc hp hx,forecast,reconstructed,
    add_sub_add_left_eq_sub,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (beta_bounds hx).1]
  exact (mul_le_of_le_one_left (mul_nonneg (beta_bounds hx).1 (abs_nonneg _))
    (direction_limit i)).trans ((mul_le_of_le_one_left (abs_nonneg _) (beta_bounds hx).2).trans
      (hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hs x hx,hx.2.1])
        ((abs_nonneg _).trans hd))))

def halfSeed : Scalar := fun _ => 1/2

theorem trial_sharp {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |reconstructed (trial halfSeed b c) 0 (Thermal.center 1) -
      ((firstBranch halfSeed).field () 0).e (Thermal.center 1)| =
      (|b|+|c|) * (3 + (|b|+|c|)) := by
  rw [abs_of_nonneg hb,abs_of_nonneg hc]
  have e : Thermal.center 1 0 = 1 := by simp [Thermal.center]
  simp only [reconstructed,trial,firstBranch,lift,liftField,deposit,halfSeed,
    e,beta_center,Pi.neg_apply,start]
  norm_num [direction]
  rw [show (3/2 + (b+c))^2 - 9/4 = (b+c)*(3+(b+c)) by ring]
  exact abs_of_nonneg (by positivity)

theorem certified_trial :
    let z := trial halfSeed (1/2048) (1/1024)
    (∃ p, Seeded halfSeed p) ∧
    (∀ p, Seeded halfSeed p → ∀ i, ∀ x ∈ box,
      |reconstructed z i x - (p.field () i).e x| ≤ 18441/4194304) ∧
    |reconstructed z 0 (Thermal.center 1) -
      ((firstBranch halfSeed).field () 0).e (Thermal.center 1)| = 18441/4194304 := by
  intro z
  have hs : Schedule halfSeed := constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨⟨_,started hs⟩,?_,?_⟩
  · intro q hq i y hy
    exact (uniform_energy hs (fun _ _ => le_rfl) (seed_constant (by norm_num : (0:ℝ) < 1/2)) hq
      (trial_residual hs (1/2048) (1/1024)) (abs_nonneg _) i hy).trans (by norm_num [abs_of_pos])
  · dsimp [z]
    rw [trial_sharp (by norm_num) (by norm_num)]
    norm_num [abs_of_pos]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.trial_residual
#print axioms Kasumi.Evolve.uniform_energy
#print axioms Kasumi.Evolve.trial_sharp
#print axioms Kasumi.Evolve.certified_trial
