import SimplexVandermonde

/-! General construction of an n-node rule of degree 2n-1 from root
brackets and moment orthogonality. This is also used to evaluate the
sixth-degree consistency test left open by the three-node formula. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {n k : ℕ} {C t w : Fin n → ℝ}

def monicValue (C : Fin n → ℝ) (x : ℝ) := x^n + ∑ j, C j * x ^ j.val

def Orthogonal (k : ℕ) (C : Fin n → ℝ) :=
  ∀ a, a < n → betaMoment k (a+n) 0 + ∑ j, C j * betaMoment k (a+j.val) 0 = 0

structure Bracket (C : Fin n → ℝ) (cut : Fin (n+1) → ℝ) : Prop where
  first : cut 0 = 0
  last : cut (Fin.last n) = 1
  strict : StrictMono cut
  flips : ∀ i : Fin n, monicValue C (cut i.castSucc) * monicValue C (cut i.succ) < 0

theorem monic_cont (C : Fin n → ℝ) : Continuous (monicValue C) := by
  unfold monicValue
  exact (continuous_id.pow _).add (continuous_finset_sum _ fun j _ =>
    continuous_const.mul (continuous_id.pow _))

theorem bracket_roots {cut : Fin (n+1) → ℝ} (h : Bracket C cut) :
    ∃ t : Fin n → ℝ, StrictMono t ∧ (∀ i, 0 < t i ∧ t i < 1) ∧
      ∀ i, monicValue C (t i) = 0 := by
  have hi (i : Fin n) : ∃ z ∈ Set.Ioo (cut i.castSucc) (cut i.succ), monicValue C z = 0 := by
    have hle : cut i.castSucc ≤ cut i.succ := (h.strict (Fin.castSucc_lt_succ i)).le
    rcases mul_neg_iff.mp (h.flips i) with h₁ | h₂
    · exact intermediate_value_Ioo' hle (monic_cont C).continuousOn ⟨h₁.2,h₁.1⟩
    · exact intermediate_value_Ioo hle (monic_cont C).continuousOn h₂
  choose T hT hr using hi
  refine ⟨T,?_,?_,hr⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hT i).2.trans_le (h.strict.monotone hle) |>.trans (hT j).1
  · intro i
    rw [← h.first,← h.last]
    exact ⟨lt_of_le_of_lt (h.strict.monotone (Fin.zero_le _)) (hT i).1,
      lt_of_lt_of_le (hT i).2 (h.strict.monotone (Fin.le_last _))⟩

def momentSum (t w : Fin n → ℝ) (a : ℕ) := ∑ i, w i * t i ^ a

theorem high_recurrence (hr : ∀ i, monicValue C (t i) = 0) (w : Fin n → ℝ) (a : ℕ) :
    momentSum t w (a+n) + ∑ j, C j * momentSum t w (a+j.val) = 0 := by
  unfold momentSum
  simp only [mul_sum]
  rw [sum_comm (f := fun j i => C j * (w i * t i ^ (a+j.val))),← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  calc
    _ = w i * t i ^ a * monicValue C (t i) := by
      rw [monicValue,mul_add,mul_sum]
      congr 1
      · rw [pow_add]; ring
      · exact sum_congr rfl fun j _ => by rw [pow_add]; ring
    _ = 0 := by rw [hr,mul_zero]

theorem complete_moments (ho : Orthogonal k C) (hr : ∀ i, monicValue C (t i) = 0)
    (hw : ∀ a, a < n → momentSum t w a = betaMoment k a 0)
    (a : ℕ) (ha : a < 2*n) : momentSum t w a = betaMoment k a 0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a < n
    · exact hw a h
    let b := a-n
    have he : b+n = a := by unfold b; omega
    have hs : ∑ j : Fin n, C j * momentSum t w (b+j.val) =
        ∑ j : Fin n, C j * betaMoment k (b+j.val) 0 :=
      sum_congr rfl fun j _ => by rw [ih (b+j.val) (by omega) (by omega)]
    have h₁ := high_recurrence hr w b
    have h₂ := ho b (by omega)
    rw [he,hs] at h₁
    rw [he] at h₂
    exact add_right_cancel (h₁.trans h₂.symm)

def InteriorNodes (R : Segment (Fin n) k (2*n-1)) :=
  StrictMono R.t ∧ ∀ i, 0 < R.t i ∧ R.t i < 1

theorem gauss_exists (hn : 0 < n) (ho : Orthogonal k C) {cut : Fin (n+1) → ℝ}
    (hb : Bracket C cut) :
    ∃ R : Segment (Fin n) k (2*n-1), InteriorNodes R ∧ ∀ i, monicValue C (R.t i) = 0 := by
  obtain ⟨t,hm,ht,hr⟩ := bracket_roots hb
  obtain ⟨w,hw⟩ := moment_fit hm.injective (fun a => betaMoment k a 0)
  let R : Segment (Fin n) k (2*n-1) :=
    ⟨t,w,fun i => ⟨(ht i).1.le,(ht i).2.le⟩,
      fun a ha => complete_moments ho hr (w := w) hw a (by omega)⟩
  exact ⟨R,⟨hm,ht⟩,hr⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.monic_cont
#print axioms Kasumi.Simplex.bracket_roots
#print axioms Kasumi.Simplex.high_recurrence
#print axioms Kasumi.Simplex.complete_moments
#print axioms Kasumi.Simplex.gauss_exists
