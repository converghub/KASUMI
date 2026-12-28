import LargeLowerSegment

/-! Lipschitz interpolation between the two endpoints and all the certified prefix sums. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
open Real
variable {h w n : ℕ} [NeZero h] [NeZero w] {R d e : ℝ}
    {H : Wave h w R d} {G : Guide}

open Window

def Guide.budget (G : Guide) (R : ℝ) (w r : ℕ) : ℕ → ℝ
  | 0 => (min r (w-r):ℕ)*R
  | k+1 => min (G.budget R w r k)
      (min (G.toll k + Cert.delta r (G.length k)*R)
        (G.toll k + Cert.delta r (w-G.length k)*R))

def Guide.limit (G : Guide) (R : ℝ) (n : ℕ) (d : ℕ → ℝ) (w x : ℕ) :=
  start d w (x/w) (x%w)*R + |d (x/w)-d (x/w+1)| * G.budget R w (x%w) n

namespace Window

omit [NeZero h] in
theorem prior_le (f : Fin w → ℝ) (hb : ∀ i, |f i| ≤ R) {r l : ℕ} (hl : l ≤ r) :
    |prior f r - prior f l| ≤ Cert.delta r l * R := by
  have hr : r = l+(r-l) := (Nat.add_sub_of_le hl).symm
  have he : prior f r - prior f l = ∑ i ∈ range (r-l), f ((l+i:ℕ):Fin w) := by
    unfold prior
    conv => lhs; lhs; rw [hr,sum_range_add]
    rw [add_sub_cancel_left]
  rw [he,Cert.delta,Nat.sub_eq_zero_of_le hl,add_zero]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range (r-l)) (fun i _ => hb ((l+i:ℕ):Fin w))

omit [NeZero h] in
theorem from_anchor (f : Fin w → ℝ) (hb : ∀ i, |f i| ≤ R) {l : ℕ} {T : ℝ}
    (h : |prior f l| ≤ T) (r : ℕ) : |prior f r| ≤ T + Cert.delta r l * R := by
  have he : |prior f r-prior f l| ≤ Cert.delta r l*R := by
    rcases le_total l r with h|h
    · exact prior_le f hb h
    rw [abs_sub_comm,show Cert.delta r l = Cert.delta l r by unfold Cert.delta; omega]
    exact prior_le f hb h
  linarith only [h,he,abs_sub_abs_le_abs_sub (prior f r) (prior f l)]

omit [NeZero h] in
theorem suffix (f : Fin w → ℝ) (hf : ∑ i, f i = 0) {l : ℕ} (hl : l ≤ w) :
    |prior f (w-l)| = |∑ i ∈ range l, f (((w-l:ℕ):Fin w)+i)| := by
  have he := (prior_full f).trans hf
  unfold prior at he
  have hh := sum_range_add (fun i : ℕ => f i) (w-l) l
  rw [Nat.sub_add_cancel hl,he] at hh
  simp only [Nat.cast_add] at hh
  rw [prior,eq_neg_of_add_eq_zero_left hh.symm,abs_neg]

omit [NeZero h] in
theorem anchored (f : Fin w → ℝ) (hf : ∑ i, f i = 0) (hb : ∀ i, |f i| ≤ R)
    (ha : ∀ j < n, |prior f (G.length j)| ≤ G.toll j ∧ |prior f (w-G.length j)| ≤ G.toll j)
    (r : ℕ) (hr : r ≤ w) : |prior f r| ≤ G.budget R w r n := by
  induction n with
  | zero => exact prior_bound f hf hb _ hr
  | succ k ih =>
    rw [Guide.budget]
    obtain ⟨hu,hv⟩ := ha k (by omega)
    exact le_min (ih (fun i hi => ha i (by omega)))
      (le_min (from_anchor f hb hu r) (from_anchor f hb hv r))

end Window

theorem Survey.lift_bound (S : Survey H G n e) (A : Finset (Label h w)) (y : Fin h)
    (hs : S.invoice A < 1) (hb : H.invoice A < 1) (hf : ∑ x : Fin w, H.atEdge A (y,x) = 0)
    {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (x : ℕ) :
    |lift u (fun x => H.atEdge A (y,x)) x| ≤ G.limit R n u w x := by
  let f (x : Fin w) := H.atEdge A (y,x)
  have ha (j : ℕ) (hj : j < n) :
      |prior f (G.length j)| ≤ G.toll j ∧ |prior f (w-G.length j)| ≤ G.toll j := by
    rw [suffix f hf (S.length j hj)]
    exact S.endpoints A hs ⟨j,hj⟩ y
  have hs' (x : Fin w) : |f x| ≤ R := H.small A hb _
  have hr := Nat.mod_lt x (NeZero.pos w)
  unfold lift flow Guide.limit
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (start_nonneg hu hr.le)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hs' _) (start_nonneg hu hr.le))
    (mul_le_mul_of_nonneg_left (anchored f hf hs' ha _ hr.le) (abs_nonneg _))

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Survey.lift_bound
