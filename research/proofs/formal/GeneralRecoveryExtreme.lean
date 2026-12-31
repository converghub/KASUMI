import GeneralRecoveryPrice

/-!
A single ambiguous report with n possible truths shows that the dimension
factor cannot be reduced. The baseline can shift numerical errors below
zero and physical heats strictly above zero.
-/
noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical

variable {ι : Type*}

def spike (u : ι → ℝ) (x i : ι) : ℝ :=
  u i + if x = i then 2 else 0

theorem spike_nonneg (u : ι → ℝ) (pos : ι → Prop) (hu : ∀ i, pos i → 0 ≤ u i)
    (x i : ι) (hi : pos i) : 0 ≤ spike u x i := by
  unfold spike
  split
  · exact add_nonneg (hu i hi) zero_le_two
  · exact add_nonneg (hu i hi) le_rfl

theorem spike_free (u : ι → ℝ) (x i : ι) : |u i + 1 - spike u x i| ≤ 1 := by
  unfold spike
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem spike_diameter (u : ι → ℝ) (x z i : ι) :
    |spike u x i - spike u z i| ≤ 2 * 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (spike_free u x i)
  obtain ⟨h3,h4⟩ := abs_le.mp (spike_free u z i)
  exact abs_le.mpr ⟨by linarith only [h2,h3], by linarith only [h1,h4]⟩

variable [Fintype ι]

theorem spike_total (u : ι → ℝ) (x : ι) : ∑ i, spike u x i = (∑ i, u i) + 2 := by
  unfold spike
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq x (fun _ => (2 : ℝ))]

variable [Nontrivial ι]

omit [Fintype ι] in
/-- With no balance constraint the example has exact optimal error one. -/
theorem spike_free_iff (u : ι → ℝ) (b : ℝ) :
    (∃ a : ι → ℝ, ∀ x i, |a i - spike u x i| ≤ b) ↔ 1 ≤ b := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    have h1 := (abs_le.mp (ha i i)).1
    have h2 := (abs_le.mp (ha j i)).2
    simp only [spike, if_true, if_neg (Ne.symm hij)] at h1 h2
    linarith only [h1,h2]
  exact fun h => ⟨fun i => u i + 1, fun x i => (spike_free u x i).trans h⟩

/-- The obstruction applies even without the sign constraints. -/
theorem spike_lower (u a : ι → ℝ) (b : ℝ) (hs : ∑ i, a i = (∑ i, u i) + 2)
    (ha : ∀ x i, |a i - spike u x i| ≤ b) : factor ι ≤ b := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have lower (i : ι) : u i + (2 - b) ≤ a i := by
    have h := (abs_le.mp (ha i i)).1
    simp only [spike, if_true] at h
    linarith only [h]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => lower i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs] at sum
  exact (div_le_iff₀ hn).mpr (by linarith only [sum])

theorem spike_iff (u : ι → ℝ) (pos : ι → Prop) (hu : ∀ i, pos i → 0 ≤ u i) (b : ℝ) :
    Guarded (fun (_ : ι) (_ : Unit) => True) (spike u) (fun _ => (∑ i, u i) + 2)
      pos (fun _ => b) ↔ factor ι ≤ b := by
  constructor
  · rintro ⟨g, hg, hb⟩
    exact spike_lower u (g ()) b (hg ()) (fun x i => (hb x () trivial i).1)
  intro h
  obtain ⟨g, hg, hb⟩ := preserve (fun (_ : ι) (_ : Unit) => True) (spike u)
    (fun _ => (∑ i, u i) + 2) pos (fun _ => 1)
    (fun x _ _ => spike_total u x) (fun x _ _ => spike_nonneg u pos hu x)
    (fun x z _ _ _ => spike_diameter u x z)
  refine ⟨g, hg, fun x y hx i => ⟨?_, (hb x y hx i).2⟩⟩
  exact (hb x y hx i).1.trans (show factor ι * 1 ≤ b by simpa using h)

theorem factor_eight : factor (Fin 8) = 7 / 4 := by
  norm_num [factor]

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.spike_nonneg
#print axioms Kasumi.General.Recovery.spike_free
#print axioms Kasumi.General.Recovery.spike_diameter
#print axioms Kasumi.General.Recovery.spike_total
#print axioms Kasumi.General.Recovery.spike_free_iff
#print axioms Kasumi.General.Recovery.spike_lower
#print axioms Kasumi.General.Recovery.spike_iff
#print axioms Kasumi.General.Recovery.factor_eight
