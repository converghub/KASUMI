import medium_fb_system

/-! Taylor bounds on one normalized time interval. The jet is allowed to
change from one interval to the next at a switch of the applied load. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified
open Set

/-- The time step and the factorial are absorbed into each coefficient.
Only orders strictly below the remainder order need continuity. -/
structure NormalizedJet (p : ℕ) (a : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ k < p, ContinuousOn (a k) (Icc 0 1)
  rate : ∀ k < p, ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt (a k) (((k:ℝ) + 1) * a (k+1) t) t

structure TaylorBounds (p : ℕ) (a : ℕ → ℝ → ℝ) (L U : ℕ → ℝ) : Prop
    extends NormalizedJet p a where
  initial : ∀ k < p, a k 0 ∈ Icc (L k) (U k)
  remainder : ∀ t ∈ Icc (0:ℝ) 1, a p t ∈ Icc (L p) (U p)

/-- Coefficient of degree k after translating the polynomial by t. -/
def translated (p : ℕ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p-k+1), ((k+j).choose k : ℝ) * c (k+j) * t^j

variable {p k : ℕ} {a b : ℕ → ℝ → ℝ} {L U : ℕ → ℝ}

theorem translated_initial (p k : ℕ) (c : ℕ → ℝ) :
    translated p c k 0 = c k := by
  rw [translated, Finset.sum_range_succ']
  simp

theorem translated_top (p : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    translated p c p t = c p := by
  simp [translated]

theorem translated_rate (c : ℕ → ℝ) (hk : k < p) (t : ℝ) :
    HasDerivAt (translated p c k) (((k:ℝ) + 1) * translated p c (k+1) t) t := by
  have h := HasDerivAt.sum (u := Finset.range (p-k+1))
    (A := fun j s => ((k+j).choose k : ℝ) * c (k+j) * s^j)
    (fun j _ => ((hasDerivAt_id' t).pow j).const_mul (((k+j).choose k : ℝ) * c (k+j)))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ', translated, Finset.mul_sum, show p-(k+1)+1 = p-k by omega]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_one, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  have hc := Nat.choose_succ_right_eq (k + (j+1)) k
  rw [Nat.add_sub_cancel_left] at hc
  have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) hc
  push_cast at hr ⊢
  rw [show k+1+j = k+(j+1) by omega]
  linear_combination -c (k + (j+1)) * t^j * hr

theorem translated_jet (p : ℕ) (c : ℕ → ℝ) : NormalizedJet p (translated p c) :=
  ⟨fun _ hk t _ => (translated_rate c hk t).continuousAt.continuousWithinAt,
   fun _ hk t _ => translated_rate c hk t⟩

/-- Compare two jets by descending from the highest order. Each difference
is nondecreasing by the comparison already proved one order higher. -/
theorem jet_compare (ha : NormalizedJet p a) (hb : NormalizedJet p b)
    (hi : ∀ j < p, a j 0 ≤ b j 0) (hp : ∀ t ∈ Icc (0:ℝ) 1, a p t ≤ b p t)
    (hk : k ≤ p) : ∀ t ∈ Icc (0:ℝ) 1, a k t ≤ b k t := by
  refine Nat.decreasingInduction
    (motive := fun j _ => ∀ t ∈ Icc (0:ℝ) 1, a j t ≤ b j t) ?_ hp hk
  intro j hj ih t ht
  have hm : MonotoneOn (fun s => b j s - a j s) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun s => ((j:ℝ) + 1) * b (j+1) s - ((j:ℝ) + 1) * a (j+1) s)
      ((hb.cont j hj).sub (ha.cont j hj))
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hb.rate j hj s hs).sub (ha.rate j hj s hs)).hasDerivWithinAt
    · intro s hs
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ih s (interior_subset hs)) (by positivity))
  exact sub_nonneg.mp ((sub_nonneg.mpr (hi j hj)).trans
    (hm (left_mem_Icc.mpr zero_le_one) ht ht.1))

theorem taylor_enclosure (h : TaylorBounds p a L U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    a 0 t ∈ Icc (∑ j ∈ Finset.range (p+1), L j * t^j)
      (∑ j ∈ Finset.range (p+1), U j * t^j) := by
  have hl := jet_compare (translated_jet p L) h.toNormalizedJet
    (fun j hj => (translated_initial p j L).le.trans (h.initial j hj).1)
    (fun s hs => (translated_top p L s).le.trans (h.remainder s hs).1) (Nat.zero_le _) t ht
  have hu := jet_compare h.toNormalizedJet (translated_jet p U)
    (fun j hj => (h.initial j hj).2.trans (translated_initial p j U).ge)
    (fun s hs => (h.remainder s hs).2.trans (translated_top p U s).ge) (Nat.zero_le _) t ht
  exact ⟨by simpa [translated] using hl, by simpa [translated] using hu⟩

theorem taylor_endpoint (h : TaylorBounds p a L U) :
    a 0 1 ∈ Icc (∑ j ∈ Finset.range (p+1), L j) (∑ j ∈ Finset.range (p+1), U j) := by
  simpa only [one_pow, mul_one] using taylor_enclosure h (right_mem_Icc.mpr zero_le_one)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.translated_initial
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.translated_top
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.translated_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.translated_jet
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.jet_compare
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_enclosure
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_endpoint
