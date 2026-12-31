import ImpactPortGain

/-! Compute the exact operator norm of the entire lift from five coordinates to eight. Higher iterations never increase this norm. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

variable {X Y : Fin 5 → ℝ} {ε : ℝ}

def modulus (h : ℝ) (m n : ℕ) := max 1 (speed h n + (2/7)*weight m n)
def retain (x : Fin 8 → ℝ) : Fin 5 → ℝ := ![x 0,x 1,x 2,x 3,x 4]

theorem retained (h : ℝ) (m n j : ℕ) (x : Fin 5 → ℝ) : retain (lift h m n j x) = x := by
  funext i
  fin_cases i <;> rfl

theorem forget {U V : Fin 8 → ℝ} (hu : ∀ i, |U i - V i| ≤ ε) :
    ∀ i, |retain U i - retain V i| ≤ ε := by
  intro i
  fin_cases i
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact hu 3
  exact hu 4

theorem upper (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (j : ℕ)
    (hx : ∀ i, |X i - Y i| ≤ ε) (i : Fin 8) :
    |lift h m n j X i - lift h m n j Y i| ≤ modulus h m n*ε := by
  have hp := (abs_nonneg _).trans (hx 0)
  have h₀ : ε ≤ modulus h m n*ε := le_mul_of_one_le_left hp (le_max_left _ _)
  have u (k : Fin 5) := (hx k).trans h₀
  have l := abs_le.mp (hx 2)
  have z := abs_le.mp (hx 3)
  fin_cases i
  · exact u 0
  · exact u 1
  · exact u 2
  · exact u 3
  · exact u 4
  · change |space m (X 2) (X 3) - space m (Y 2) (Y 3)| ≤ _
    rw [space,space,←mul_sub,abs_mul,abs_neg,abs_of_pos (face_bounds hm).1]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (face_bounds hm).2)
    exact le_trans (abs_le.mpr (by constructor <;> linarith only [l.1,l.2,z.1,z.2,hp])) h₀
  · change |time h m n (X 1) (X 2) (X 3) - time h m n (Y 1) (Y 2) (Y 3)| ≤ _
    rw [time,time,add_sub_add_comm,←mul_sub,←mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (speed_pos hh hn),abs_of_pos (weight_bounds hm hn).1]
    have e : |(X 2/4-X 3/28)-(Y 2/4-Y 3/28)| ≤ 2/7*ε :=
      abs_le.mpr (by constructor <;> linarith only [l.1,l.2,z.1,z.2])
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hx 1) (speed_pos hh hn).le)
      (mul_le_mul_of_nonneg_left e (weight_bounds hm hn).1.le))
    rw [show speed h n * ε + weight m n * (2 / 7 * ε) =
      (speed h n + 2/7*weight m n)*ε by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp
  change |damping h n j * X 1 - damping h n j * Y 1| ≤ _
  rw [←mul_sub,abs_mul,abs_of_neg (damping_bounds hh hn j).2]
  apply le_trans _ (u 1)
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [(damping_bounds hh hn j).1,
    (eps_bounds hh j).2.1])

theorem isometric (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hs : Safe h m n)
    (j : ℕ) (X Y : Fin 5 → ℝ) :
    (∀ i, |lift h m n j X i-lift h m n j Y i| ≤ ε) ↔ ∀ i, |X i-Y i| ≤ ε := by
  constructor
  · intro hx
    simpa only [retained] using forget hx
  intro hx i
  simpa only [modulus,max_eq_left (show speed h n+2/7*weight m n ≤ 1 from hs),one_mul]
    using upper hm hn hh j hx i

theorem sharp (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (j : ℕ) :
    IsLeast {B : ℝ | ∀ X Y : Fin 5 → ℝ, (∀ i, |X i-Y i| ≤ 1) →
      ∀ i, |lift h m n j X i-lift h m n j Y i| ≤ B} (modulus h m n) := by
  refine ⟨fun _ _ hx i => by simpa using upper hm hn hh j hx i,?_⟩
  intro B HB
  let X : Fin 5 → ℝ := ![1,1,1,-1,1]
  have hx : ∀ i, |X i - (0 : Fin 5 → ℝ) i| ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [X]
  refine max_le ?_ ?_
  · simpa [lift,X] using HB X 0 hx 0
  have e := (le_abs_self _).trans (HB X 0 hx 6)
  change time h m n 1 1 (-1) - time h m n 0 0 0 ≤ B at e
  unfold time at e
  linarith only [e]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.retained
#print axioms Kasumi.Impact.Port.forget
#print axioms Kasumi.Impact.Port.upper
#print axioms Kasumi.Impact.Port.isometric
#print axioms Kasumi.Impact.Port.sharp
