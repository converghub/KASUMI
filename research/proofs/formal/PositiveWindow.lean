import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic.Ring

/-!
A pair of opposite, one-sided mean value identities forces constancy on
the additive monoid of active displacements. No boundedness, continuity,
or integrability hypothesis on the profile is used.
-/

namespace Kasumi.Positive

/-- Mean value law for a profile on the integers. Zero weights are permitted. -/
structure MeanLaw (h : ℤ → ℝ) (s : Finset ℕ) (w : ℕ → ℝ) (step : ℕ → ℤ) : Prop where
  nonneg : ∀ j ∈ s, 0 ≤ w j
  moves : ∃ j ∈ s, 0 < j ∧ 0 < w j
  balance : ∀ i : ℤ, ∑ j ∈ s, w j * h (i + step j) = ∑ j ∈ s, w j * h i

variable {h : ℤ → ℝ} {s t : Finset ℕ} {w v : ℕ → ℝ} {step : ℕ → ℤ}

/-- A maximum propagates along every active edge. -/
theorem propagate (H : MeanLaw h s w step) (i : ℤ)
    (hi : ∀ j ∈ s, 0 < w j → h (i + step j) ≤ h i)
    {k : ℕ} (hk : k ∈ s) (hw : 0 < w k) : h (i + step k) = h i := by
  refine (hi k hk hw).eq_or_lt.resolve_right ?_
  intro strict
  apply (H.balance i).not_lt
  refine Finset.sum_lt_sum ?_ ⟨k, hk, mul_lt_mul_of_pos_left strict hw⟩
  intro j hj
  rcases (H.nonneg j hj).eq_or_lt with heq | hpos
  · simp [← heq]
  · exact mul_le_mul_of_nonneg_left (hi j hj hpos) hpos.le

/-- Some nonzero move does not decrease the profile. -/
theorem uphill (H : MeanLaw h s w step) (hz : step 0 = 0) (i : ℤ) :
    ∃ j ∈ s, 0 < j ∧ 0 < w j ∧ h i ≤ h (i + step j) := by
  by_contra! hn
  obtain ⟨k, hk, hkp, hw⟩ := H.moves
  apply (H.balance i).not_lt
  refine Finset.sum_lt_sum ?_ ⟨k, hk, mul_lt_mul_of_pos_left (hn k hk hkp hw) hw⟩
  intro j hj
  by_cases hj0 : j = 0
  · simp [hj0, hz]
  rcases (H.nonneg j hj).eq_or_lt with heq | hpos
  · simp [← heq]
  · exact mul_le_mul_of_nonneg_left (hn j hj (Nat.pos_of_ne_zero hj0) hpos).le hpos.le

/-- In the integers, both directions of motion give a return path.
For example, to cancel i ≥ 0, move by i exactly q-1 times and by -q exactly i times. -/
theorem return_path (M : AddSubmonoid ℤ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpm : (p : ℤ) ∈ M) (hqm : -(q : ℤ) ∈ M) {i : ℤ} (hi : i ∈ M) : -i ∈ M := by
  by_cases hn : 0 ≤ i
  · have hm := M.add_mem (M.nsmul_mem hi (q - 1)) (M.nsmul_mem hqm i.toNat)
    rw [nsmul_eq_mul, nsmul_eq_mul, Int.natCast_sub hq, Int.natCast_one, Int.toNat_of_nonneg hn] at hm
    convert hm using 1
    ring
  · have hm := M.add_mem (M.nsmul_mem hi (p - 1)) (M.nsmul_mem hpm (-i).toNat)
    rw [nsmul_eq_mul, nsmul_eq_mul, Int.natCast_sub hp, Int.natCast_one,
      Int.toNat_of_nonneg (show 0 ≤ -i by omega)] at hm
    convert hm using 1
    ring

/-- The reachable shifts, counting only strictly positive weights. -/
def moves (s t : Finset ℕ) (w v : ℕ → ℝ) : Set ℤ :=
  {d | (∃ j ∈ s, 0 < w j ∧ d = (j : ℤ)) ∨ (∃ j ∈ t, 0 < v j ∧ d = -(j : ℤ))}

/-- A finite central window already contains a maximum over the unbounded orbit. -/
theorem max_on_orbit (F : MeanLaw h s w (fun j => j))
    (B : MeanLaw h t v (fun j => -(j : ℤ))) :
    ∃ m ∈ AddSubmonoid.closure (moves s t w v),
      ∀ i ∈ AddSubmonoid.closure (moves s t w v), h i ≤ h m := by
  classical
  let M := AddSubmonoid.closure (moves s t w v)
  let r : ℤ := ((s ∪ t).sup id : ℕ)
  let window := (Finset.Icc (-r) r).filter (· ∈ M)
  have r0 : 0 ≤ r := Int.natCast_nonneg _
  have zero : 0 ∈ window :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨neg_nonpos.mpr r0, r0⟩, M.zero_mem⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image window h ⟨0, zero⟩
  refine ⟨m, (Finset.mem_filter.mp hm).2, ?_⟩
  intro i hi
  induction i using (measure Int.natAbs).wf.induction with
  | h i ih =>
    by_cases hlo : i < -r
    · obtain ⟨j, hj, hj0, hjw, hstep⟩ := uphill F rfl i
      have hjr : (j : ℤ) ≤ r := Int.ofNat_le.mpr
        (Finset.le_sup (f := id) (Finset.mem_union_left t hj))
      have hjm : (j : ℤ) ∈ M := AddSubmonoid.subset_closure (Or.inl ⟨j, hj, hjw, rfl⟩)
      refine hstep.trans (ih (i + j) ?_ (M.add_mem hi hjm))
      change (i + j).natAbs < i.natAbs
      omega
    by_cases hhi : r < i
    · obtain ⟨j, hj, hj0, hjv, hstep⟩ := uphill B rfl i
      have hjr : (j : ℤ) ≤ r := Int.ofNat_le.mpr
        (Finset.le_sup (f := id) (Finset.mem_union_right s hj))
      have hjm : -(j : ℤ) ∈ M := AddSubmonoid.subset_closure (Or.inr ⟨j, hj, hjv, rfl⟩)
      refine hstep.trans (ih (i + -(j : ℤ)) ?_ (M.add_mem hi hjm))
      change (i + -(j : ℤ)).natAbs < i.natAbs
      omega
    exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩, hi⟩)


/-- Simultaneous one-sided mean laws imply equality on the whole reachable orbit.
In particular the two sets of displacements need not contain the unit step. -/
theorem constant_on_orbit (F : MeanLaw h s w (fun j => j))
    (B : MeanLaw h t v (fun j => -(j : ℤ)))
    {d : ℤ} (hd : d ∈ AddSubmonoid.closure (moves s t w v)) : h d = h 0 := by
  let M := AddSubmonoid.closure (moves s t w v)
  obtain ⟨m, hm, hmax⟩ := max_on_orbit F B
  have extend : ∀ e ∈ M, ∀ i ∈ M, h i = h m → h (i + e) = h m := by
    intro e he
    induction he using AddSubmonoid.closure_induction with
    | mem e he =>
      intro i hi hi'
      rcases he with ⟨j, hj, hw, rfl⟩ | ⟨j, hj, hv, rfl⟩
      · refine (propagate F i ?_ hj hw).trans hi'
        intro k hk hwk
        rw [hi']
        exact hmax _ (M.add_mem hi (AddSubmonoid.subset_closure (Or.inl ⟨k, hk, hwk, rfl⟩)))
      · refine (propagate B i ?_ hj hv).trans hi'
        intro k hk hvk
        rw [hi']
        exact hmax _ (M.add_mem hi (AddSubmonoid.subset_closure (Or.inr ⟨k, hk, hvk, rfl⟩)))
    | one =>
      intro i _ hi'
      simpa using hi'
    | mul a b ha _ ia ib =>
      intro i hi hi'
      rw [← add_assoc]
      exact ib _ (M.add_mem hi ha) (ia _ hi hi')
  obtain ⟨p, hp, hp0, hpw⟩ := F.moves
  obtain ⟨q, hq, hq0, hqv⟩ := B.moves
  have hpm : (p : ℤ) ∈ M := AddSubmonoid.subset_closure (Or.inl ⟨p, hp, hpw, rfl⟩)
  have hqm : -(q : ℤ) ∈ M := AddSubmonoid.subset_closure (Or.inr ⟨q, hq, hqv, rfl⟩)
  have hzero : h 0 = h m := by
    simpa using extend _ (return_path M hp0 hq0 hpm hqm hm) _ hm rfl
  simpa using (extend _ hd _ M.zero_mem hzero).trans hzero.symm

end Kasumi.Positive
#print axioms Kasumi.Positive.propagate
#print axioms Kasumi.Positive.uphill
#print axioms Kasumi.Positive.return_path
#print axioms Kasumi.Positive.max_on_orbit
#print axioms Kasumi.Positive.constant_on_orbit
