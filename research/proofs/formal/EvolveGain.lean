import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith

/-! Block estimates for a finite family of possibly infinite dimensional spaces.
The gain is allowed to be larger than one on individual rows. -/
noncomputable section
namespace Kasumi.Evolve
open Finset Function Metric Set
open scoped NNReal

variable {I : Type*} [Fintype I]

def step (A : I → I → ℝ) (v : I → ℝ) (i : I) := ∑ j, A i j * v j

def gain (A : I → I → ℝ) (n : ℕ) := (step A)^[n] (fun _ => 1)

variable {A : I → I → ℝ}

theorem step_mono (ha : ∀ i j, 0 ≤ A i j) {u v : I → ℝ} (h : ∀ i, u i ≤ v i) (i : I) :
    step A u i ≤ step A v i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha i j)

theorem gain_nonneg (ha : ∀ i j, 0 ≤ A i j) (n : ℕ) (i : I) :
    0 ≤ gain A n i := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [gain, iterate_succ_apply']
    exact sum_nonneg fun j _ => mul_nonneg (ha i j) (ih j)

theorem gain_scale (n : ℕ) (i : I) (a : ℝ) :
    step A (fun j => gain A n j * a) i = gain A (n+1) i * a := by
  simp [gain, iterate_succ_apply', step, sum_mul, mul_assoc]

/-- Compare any error vector with any proposed bound. No sign condition
on the difference and no invertibility hypothesis on the gain matrix. -/
theorem compare_box (ha : ∀ i j, 0 ≤ A i j) {n : ℕ} {k : ℝ} (hk : k < 1)
    (hg : ∀ i, gain A n i ≤ k) {d r : I → ℝ}
    (h : ∀ i, d i - r i ≤ step A (fun j => d j - r j) i) (i : I) :
    d i ≤ r i := by
  obtain ⟨p, _, hm⟩ := exists_max_image univ (fun j => d j - r j) ⟨i, mem_univ i⟩
  have top : ∀ j, d j - r j ≤ d p - r p := fun j => hm j (mem_univ j)
  by_contra! hi
  have hp : 0 < d p - r p := (sub_pos.mpr hi).trans_le (top i)
  have hb : ∀ m j, d j - r j ≤ gain A m j * (d p - r p) := by
    intro m
    induction m with
    | zero => simpa [gain] using top
    | succ m ih =>
      intro j
      rw [← gain_scale]
      exact (h j).trans (step_mono ha ih j)
  exact not_lt_of_ge (hb n p) (mul_lt_of_lt_one_left hp ((hg p).trans_lt hk))

variable {E : I → Type*} [∀ i, MetricSpace (E i)]

def tube (c : ∀ i, E i) (r : I → ℝ) : Set (∀ i, E i) :=
  {x | ∀ i, dist (x i) (c i) ≤ r i}

omit [Fintype I] in
theorem tube_closed (c : ∀ i, E i) (r : I → ℝ) : IsClosed (tube c r) := by
  unfold tube
  rw [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le
    ((continuous_apply i).dist continuous_const) continuous_const

omit [Fintype I] in
theorem tube_center (c : ∀ i, E i) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    c ∈ tube c r := fun i => by simpa using hr i

def Influence (T : (∀ i, E i) → (∀ i, E i)) (D : Set (∀ i, E i)) (A : I → I → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i, dist (T x i) (T y i) ≤ step A (fun j => dist (x j) (y j)) i

variable {T : (∀ i, E i) → (∀ i, E i)} {D : Set (∀ i, E i)}

theorem iterate_bound (ha : ∀ i j, 0 ≤ A i j) (ht : Influence T D A)
    (hs : MapsTo T D D) (x y : D) (n : ℕ) (i : I) :
    dist (((hs.restrict T D D)^[n] x).val i) (((hs.restrict T D D)^[n] y).val i) ≤
      gain A n i * dist x y := by
  induction n generalizing i with
  | zero =>
    simpa [gain] using (dist_le_pi_dist x.val y.val i)
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← gain_scale]
    exact (ht _ ((hs.restrict T D D)^[n] x).property _
      ((hs.restrict T D D)^[n] y).property i).trans (step_mono ha ih i)

/-- Every fixed point in the verification set obeys all inequalities
of the form defect + A * b ≤ b, even for a new predictor. -/
theorem posterior (ha : ∀ i j, 0 ≤ A i j) (ht : Influence T D A)
    {n : ℕ} {k : ℝ} (hk : k < 1) (hg : ∀ i, gain A n i ≤ k)
    {u : ∀ i, E i} (hu : u ∈ D) (hf : T u = u) (z : ∀ i, E i) (hz : z ∈ D)
    (b : I → ℝ) (hb : ∀ i, dist (T z i) (z i) + step A b i ≤ b i) :
    u ∈ tube z b := by
  intro i
  apply compare_box ha hk hg (d := fun j => dist (u j) (z j)) _ i
  intro j
  have h := ht u hu z hz j
  rw [hf] at h
  have e : step A (fun l => dist (u l) (z l) - b l) j =
      step A (fun l => dist (u l) (z l)) j - step A b j := by
    simp [step, mul_sub, sum_sub_distrib]
  rw [e]
  linarith only [dist_triangle (u j) (T z j) (z j), h, hb j]

variable [∀ i, CompleteSpace (E i)]

theorem unique_fixed (ha : ∀ i j, 0 ≤ A i j) (ht : Influence T D A)
    (hs : MapsTo T D D) (hc : IsClosed D) (hd : D.Nonempty)
    {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hg : ∀ i, gain A n i ≤ k) :
    ∃! u, u ∈ D ∧ T u = u := by
  let S := hs.restrict T D D
  letI := hc.isComplete.completeSpace_coe
  letI : Nonempty D := hd.to_subtype
  have hc' : ContractingWith ⟨k,hk0⟩ S^[n] := by
    refine ⟨show k < 1 from hk, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (S^[n] x).val (S^[n] y).val ≤ k * dist x y
    exact (dist_pi_le_iff (mul_nonneg hk0 dist_nonneg)).mpr fun i =>
      (iterate_bound ha ht hs x y n i).trans
        (mul_le_mul_of_nonneg_right (hg i) dist_nonneg)
  let u := hc'.fixedPoint S^[n]
  have hfu : S u = u := hc'.isFixedPt_fixedPoint_iterate
  refine ⟨u.val, ⟨u.property, congrArg Subtype.val hfu⟩, ?_⟩
  rintro v ⟨hv,hfv⟩
  have fix : IsFixedPt S (⟨v,hv⟩ : D) := Subtype.ext hfv
  exact congrArg Subtype.val (hc'.fixedPoint_unique (fix.iterate n))

theorem existence_box (ha : ∀ i j, 0 ≤ A i j) {c : ∀ i, E i} {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i) (ht : Influence T (tube c r) A)
    (hdef : ∀ i, dist (T c i) (c i) + step A r i ≤ r i)
    {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hg : ∀ i, gain A n i ≤ k) :
    ∃! u, u ∈ tube c r ∧ T u = u := by
  have hc := tube_center c hr
  refine unique_fixed ha ht ?_ (tube_closed c r) ⟨c,hc⟩ hk0 hk hg
  intro x hx i
  have h := (ht x hx c hc i).trans (step_mono ha hx i)
  linarith only [h, dist_triangle (T x i) (T c i) (c i), hdef i]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.step_mono
#print axioms Kasumi.Evolve.gain_nonneg
#print axioms Kasumi.Evolve.gain_scale
#print axioms Kasumi.Evolve.compare_box
#print axioms Kasumi.Evolve.tube_closed
#print axioms Kasumi.Evolve.tube_center
#print axioms Kasumi.Evolve.iterate_bound
#print axioms Kasumi.Evolve.posterior
#print axioms Kasumi.Evolve.unique_fixed
#print axioms Kasumi.Evolve.existence_box
