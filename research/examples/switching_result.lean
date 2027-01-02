import EvolveResidual
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.LocallyFinite

/-! A single correction bound for a residual with several smooth branches.
A locally finite closed cover gives a common branch for nearby points along
a segment. Continuous induction then transports the row bounds across the
whole segment without a list of crossing times.

The contact specialization uses the exact positive part of each affine gap.
The feedback example has a nonzero defect at the center and a nonsmooth root.
Discontinuous residuals and set-valued contact laws are outside this model. -/
noncomputable section
namespace Kasumi.Evolve.Switching
open Filter Set Topology

/-- Pointwise local metric bounds along a segment imply the endpoint bound.
The neighbourhood sizes need not be uniform. -/
theorem segment_bound {V : Type*} [PseudoMetricSpace V] {f : ℝ → V} {K : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s,
      dist (f t) (f s) ≤ dist t s * K) :
    dist (f 0) (f 1) ≤ K := by
  have hc : ContinuousOn f (Icc 0 1) := by
    intro s hs
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (h s hs) ?_
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_id.dist continuous_const).mul continuous_const).tendsto' _ _ (by simp)
  let S := {t : ℝ | dist (f 0) (f t) ≤ t * K}
  have closed : IsClosed (S ∩ Icc 0 1) := by
    rw [Set.inter_comm]
    exact isClosed_Icc.isClosed_le ((continuous_const.dist continuous_id).comp_continuousOn hc)
      (continuousOn_id.mul continuousOn_const)
  have start : (0 : ℝ) ∈ S := by simp [S]
  have along : Icc (0 : ℝ) 1 ⊆ S := by
    apply closed.Icc_subset_of_forall_mem_nhdsWithin start
    rintro s ⟨hs, hs0, hs1⟩
    rw [← nhdsWithin_Ioc_eq_nhdsGT hs1]
    have sub : Ioc s 1 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨hs0.trans ht.1.le, ht.2⟩
    filter_upwards [self_mem_nhdsWithin,
      (h s ⟨hs0, hs1.le⟩).filter_mono (nhdsWithin_mono s sub)] with t ht hst
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le), dist_comm (f t)] at hst
    exact (dist_triangle (f 0) (f s) (f t)).trans
      ((add_le_add hs hst).trans_eq (by rw [← add_mul, add_sub_cancel]))
  simpa [S] using along (right_mem_Icc.mpr zero_le_one)

variable {I : Type*} [Fintype I]
  {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {T : (∀ i, E i) → (∀ i, E i)} {D : Set (∀ i, E i)} {A : I → I → ℝ}
  {L : Type*} {P : L → Set (∀ i, E i)}

/-- Glue block estimates on a locally finite closed cover of a convex domain.
Only the domain must be convex for this step. -/
theorem influence_of_cover (cv : Convex ℝ D) (lf : LocallyFinite P)
    (cl : ∀ l, IsClosed (P l)) (cover : ∀ x ∈ D, ∃ l, x ∈ P l)
    (piece : ∀ l, Influence T (D ∩ P l) A) :
    Influence T D A := by
  intro x hx y hy i
  let g := (AffineMap.lineMap x y : ℝ → (∀ i, E i))
  have seg : MapsTo g (Icc 0 1) D := cv.mapsTo_lineMap hx hy
  have cg : Continuous g := (lipschitzWith_lineMap x y).continuous
  suffices dist (T (g 0) i) (T (g 1) i) ≤ step A (fun j => dist (x j) (y j)) i by
    simpa [g] using this
  apply segment_bound (f := fun t => T (g t) i)
  intro s hs
  have near := (cg.tendsto s).eventually (lf.eventually_subset cl (g s))
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with t ht hst
  obtain ⟨l, hl⟩ := cover (g t) (seg ht)
  have h := piece l (g t) ⟨seg ht, hl⟩ (g s) ⟨seg hs, hst hl⟩ i
  have scale (j : I) : dist (g t j) (g s j) = dist t s * dist (x j) (y j) :=
    dist_lineMap_lineMap (x j) (y j) t s
  apply h.trans_eq
  simp only [step, scale, Finset.mul_sum, mul_left_comm (dist t s)]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : (∀ i, E i) → Y} {B : Y →L[ℝ] (∀ i, E i)}

/-- On overlaps, the residual is single-valued but its branch derivatives
may differ. No derivative on the union of the branches is required. -/
theorem influence_of_derivatives (cv : Convex ℝ D)
    (lf : LocallyFinite P) (cl : ∀ l, IsClosed (P l)) (cp : ∀ l, Convex ℝ (P l))
    (cover : ∀ x ∈ D, ∃ l, x ∈ P l)
    {J : L → (∀ i, E i) → (∀ i, E i) →L[ℝ] Y}
    (hd : ∀ l, ∀ x ∈ D ∩ P l, HasFDerivWithinAt R (J l x) (D ∩ P l) x)
    (rows : ∀ l, ∀ x ∈ D ∩ P l, ∀ v : (∀ i, E i), ∀ i,
      ‖v i - B (J l x v) i‖ ≤ step A (fun j => ‖v j‖) i) :
    Influence (correct R B) D A :=
  influence_of_cover cv lf cl cover fun l =>
    influence_of_derivative (cv.inter (cp l)) (hd l) (rows l)

/-- Existence, uniqueness in the tube and posterior component enclosures
for switching residuals, including infinite-dimensional field blocks. -/
theorem validate [∀ i, CompleteSpace (E i)] {c : ∀ i, E i} {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i j, 0 ≤ A i j)
    (faithful : ∀ x ∈ tube c r, B (R x) = 0 → R x = 0)
    (lf : LocallyFinite P) (cl : ∀ l, IsClosed (P l)) (cp : ∀ l, Convex ℝ (P l))
    (cover : ∀ x ∈ tube c r, ∃ l, x ∈ P l)
    {J : L → (∀ i, E i) → (∀ i, E i) →L[ℝ] Y}
    (hd : ∀ l, ∀ x ∈ tube c r ∩ P l, HasFDerivWithinAt R (J l x) (tube c r ∩ P l) x)
    (rows : ∀ l, ∀ x ∈ tube c r ∩ P l, ∀ v : (∀ i, E i), ∀ i,
      ‖v i - B (J l x v) i‖ ≤ step A (fun j => ‖v j‖) i)
    (hdef : ∀ i, ‖B (R c) i‖ + step A r i ≤ r i)
    {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hg : ∀ i, gain A n i ≤ k) :
    ∃ u ∈ tube c r, R u = 0 ∧ (∀ v ∈ tube c r, R v = 0 → v = u) ∧
      ∀ z ∈ tube c r, ∀ b : I → ℝ, (∀ i, ‖B (R z) i‖ + step A b i ≤ b i) →
        u ∈ tube z b := by
  have ht := influence_of_derivatives (tube_convex c r) lf cl cp cover hd rows
  obtain ⟨u, ⟨hu, hf⟩, unique⟩ := existence_box ha hr ht
    (fun i => by rw [correction_defect]; exact hdef i) hk0 hk hg
  refine ⟨u, hu, (no_hidden_residual faithful hu).mp hf, ?_, ?_⟩
  · exact fun v hv h => unique v ⟨hv, (no_hidden_residual faithful hv).mpr h⟩
  · intro z hz b hb
    exact posterior ha ht hk hg hu hf z hz b (fun i => by rw [correction_defect]; exact hb i)

section Contact
variable {H : Type*} [Fintype H] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Active and inactive half spaces both contain zero-gap states. -/
def region (g : H → X →L[ℝ] ℝ) (d : H → ℝ) (a : H → Bool) : Set X :=
  {x | ∀ h, if a h then d h ≤ g h x else g h x ≤ d h}

/-- A smooth base residual plus a finite family of unilateral penalties.
The load vectors may couple different equations. -/
def contact (F : X → Y) (g : H → X →L[ℝ] ℝ) (d : H → ℝ) (q : H → Y) (x : X) :=
  F x + ∑ h, max 0 (g h x - d h) • q h

def contactJacobian (J : X → X →L[ℝ] Y) (g : H → X →L[ℝ] ℝ)
    (q : H → Y) (a : H → Bool) (x : X) :=
  J x + ∑ h, if a h then (g h).smulRight (q h) else 0

variable {g : H → X →L[ℝ] ℝ} {d : H → ℝ} {a : H → Bool}

omit [Fintype H] in
theorem region_closed (g : H → X →L[ℝ] ℝ) (d : H → ℝ) (a : H → Bool) :
    IsClosed (region g d a) := by
  unfold region
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro h
  by_cases ha : a h = true
  · simp only [ha, if_true]
    exact isClosed_le continuous_const (g h).continuous
  · simp only [ha, if_false]
    exact isClosed_le (g h).continuous continuous_const

omit [Fintype H] in
theorem region_convex (g : H → X →L[ℝ] ℝ) (d : H → ℝ) (a : H → Bool) :
    Convex ℝ (region g d a) := by
  unfold region
  rw [Set.setOf_forall]
  apply convex_iInter
  intro h
  by_cases ha : a h = true
  · simp only [ha, if_true]
    exact convex_halfSpace_ge (g h).isLinear (d h)
  · simp only [ha, if_false]
    exact convex_halfSpace_le (g h).isLinear (d h)

omit [Fintype H] in
theorem region_cover (g : H → X →L[ℝ] ℝ) (d : H → ℝ) (x : X) :
    ∃ a, x ∈ region g d a := by
  refine ⟨fun h => decide (d h ≤ g h x), fun h => ?_⟩
  simp only [decide_eq_true_eq]
  split
  · assumption
  · exact le_of_not_ge ‹_›

theorem contact_derivative {F : X → Y} {J : X → X →L[ℝ] Y} {q : H → Y}
    {S : Set X} {x : X} (hx : x ∈ region g d a) (hf : HasFDerivWithinAt F (J x) S x) :
    HasFDerivWithinAt (contact F g d q) (contactJacobian J g q a x)
      (S ∩ region g d a) x := by
  refine (hf.mono inter_subset_left).add (HasFDerivWithinAt.sum
    (A := fun h y => max 0 (g h y - d h) • q h)
    (A' := fun h => if a h then (g h).smulRight (q h) else 0) ?_)
  intro h _
  by_cases ha : a h = true
  · simp only [ha, if_true]
    have active (z : X) (hz : z ∈ region g d a) :
        max 0 (g h z - d h) = g h z - d h :=
      max_eq_right (sub_nonneg.mpr (by simpa [ha] using hz h))
    refine (((g h).hasFDerivAt.hasFDerivWithinAt.sub_const (d h)).smul_const (q h)).congr
      (fun z hz => ?_) ?_
    · rw [active z hz.2]
    · rw [active x hx]
  · simp only [ha, if_false]
    have inactive (z : X) (hz : z ∈ region g d a) :
        max 0 (g h z - d h) = 0 :=
      max_eq_left (sub_nonpos.mpr (by simpa [ha] using hz h))
    refine (hasFDerivWithinAt_const (0 : Y) x _).congr (fun z hz => ?_) ?_
    · rw [inactive z hz.2, zero_smul]
    · rw [inactive x hx, zero_smul]

end Contact

/-- A sufficient estimate for all contact masks at once. This can avoid
enumerating active sets at the cost of discarding cancellation. -/
theorem contact_rows {H : Type*} [Fintype H] {g : H → (∀ i, E i) →L[ℝ] ℝ}
    {q : H → Y} {J : (∀ i, E i) → (∀ i, E i) →L[ℝ] Y}
    {x v : ∀ i, E i} {i : I}
    (hrow : ‖v i - B (J x v) i‖ + ∑ h, |g h v| * ‖B (q h) i‖ ≤
      step A (fun j => ‖v j‖) i) (a : H → Bool) :
    ‖v i - B (contactJacobian J g q a x v) i‖ ≤ step A (fun j => ‖v j‖) i := by
  rw [contactJacobian, ContinuousLinearMap.add_apply, map_add, Pi.add_apply, ← sub_sub]
  apply (norm_sub_le _ _).trans
  refine (add_le_add le_rfl ?_).trans hrow
  rw [ContinuousLinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro h _
  by_cases ha : a h = true
  · simp [ha, norm_smul, Real.norm_eq_abs]
  · rw [if_neg ha, ContinuousLinearMap.zero_apply, map_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Validation for a finite set of potential contacts. Only the base term
requires a derivative on the whole tube. At simultaneous contacts the row
bound is checked for each compatible choice of active constraints. -/
theorem validate_contact [∀ i, CompleteSpace (E i)] {H : Type*} [Fintype H]
    {g : H → (∀ i, E i) →L[ℝ] ℝ} {d : H → ℝ} {q : H → Y}
    {c : ∀ i, E i} {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i j, 0 ≤ A i j)
    (faithful : ∀ x ∈ tube c r, B (contact R g d q x) = 0 → contact R g d q x = 0)
    {J : (∀ i, E i) → (∀ i, E i) →L[ℝ] Y}
    (hd : ∀ x ∈ tube c r, HasFDerivWithinAt R (J x) (tube c r) x)
    (rows : ∀ a, ∀ x ∈ tube c r ∩ region g d a, ∀ v : (∀ i, E i), ∀ i,
      ‖v i - B (contactJacobian J g q a x v) i‖ ≤ step A (fun j => ‖v j‖) i)
    (hdef : ∀ i, ‖B (contact R g d q c) i‖ + step A r i ≤ r i)
    {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hg : ∀ i, gain A n i ≤ k) :
    ∃ u ∈ tube c r, contact R g d q u = 0 ∧
      (∀ v ∈ tube c r, contact R g d q v = 0 → v = u) ∧
      ∀ z ∈ tube c r, ∀ b : I → ℝ,
        (∀ i, ‖B (contact R g d q z) i‖ + step A b i ≤ b i) → u ∈ tube z b :=
  validate hr ha faithful (locallyFinite_of_finite (region g d))
    (region_closed g d) (region_convex g d) (fun x _ => region_cover g d x)
    (fun _ x hx => contact_derivative hx.2 (hd x hx.1)) rows hdef hk0 hk hg

namespace Feedback

abbrev State := Fin 2 → ℝ

def base : State →L[ℝ] State :=
  ContinuousLinearMap.id ℝ State -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight ![0, 1 / 4]

def gap : Unit → State →L[ℝ] ℝ := fun _ => ContinuousLinearMap.proj 1
def load : Unit → State := fun _ => ![-2, 0]
def residual : State → State := contact base gap 0 load
def matrix : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![1 / 4, 0]]
def center : State := ![0, 1 / 2]
def radius : State := ![4, 3 / 2]

theorem equations (x : State) :
    residual x 0 = x 0 - 2 * max 0 (x 1) ∧ residual x 1 = x 1 - x 0 / 4 := by
  norm_num [residual, base, contact, gap, load, Fintype.sum_unique, Matrix.vecHead, Matrix.vecTail]
  constructor <;> ring

/-- The first row alone amplifies perturbations. Two steps halve them. -/
theorem gains : gain matrix 1 0 = 2 ∧ ∀ i, gain matrix 2 i = 1 / 2 := by
  norm_num [gain, Function.iterate_succ_apply', step, Fin.sum_univ_two, Fin.forall_fin_two, matrix]

theorem rows (a : Unit → Bool) (x v : State) :
    ∀ i, ‖v i - contactJacobian (fun _ => base) gap load a x v i‖ ≤
      step matrix (fun j => ‖v j‖) i := by
  intro i
  refine contact_rows (E := fun _ : Fin 2 => ℝ) (B := ContinuousLinearMap.id ℝ State)
    (J := fun _ => base) (g := gap) (q := load) (A := matrix) (x := x) (v := v) (i := i) ?_ a
  revert i
  norm_num [Fin.forall_fin_two, Fintype.sum_unique, base, gap, load, step, matrix,
    Fin.sum_univ_two, Real.norm_eq_abs, abs_mul, abs_div, mul_comm, Matrix.vecHead, Matrix.vecTail]

/-- A finite, genuinely two-way coupled example. The verification tube
straddles the switch and the predictor itself is not a root. -/
theorem validated :
    ∃ u ∈ tube center radius, residual u = 0 ∧
      (∀ v ∈ tube center radius, residual v = 0 → v = u) ∧
      ∀ z ∈ tube center radius, ∀ b : State,
        (∀ i, ‖residual z i‖ + step matrix b i ≤ b i) → u ∈ tube z b := by
  refine validate_contact (E := fun _ : Fin 2 => ℝ) (B := ContinuousLinearMap.id ℝ State)
    (A := matrix) (g := gap) (d := 0) (q := load) (R := base) (J := fun _ => base)
    (c := center) (r := radius) (n := 2) (k := 1 / 2)
    ?_ ?_ (fun _ _ h => h) (fun _ _ => base.hasFDerivAt.hasFDerivWithinAt)
    (fun a x _ => rows a x) ?_ (by norm_num) (by norm_num) (fun i => (gains.2 i).le)
  · norm_num [Fin.forall_fin_two, radius]
  · norm_num [Fin.forall_fin_two, matrix]
  · norm_num [Fin.forall_fin_two, contact, Fintype.sum_unique, base, gap, load, center,
      radius, step, matrix, Fin.sum_univ_two, Real.norm_eq_abs, abs_div]

/-- A second predictor lies on the opposite branch. Its residual proves
smaller error radii without rechecking any derivatives. -/
theorem refinement (u : State) (hu : u ∈ tube center radius) (h : residual u = 0) :
    u ∈ tube (![0, -1 / 8] : State) ![1 / 2, 1 / 4] := by
  obtain ⟨w, _, _, unique, post⟩ := validated
  rw [unique u hu h]
  apply post
  · norm_num [tube, Fin.forall_fin_two, center, radius, Real.dist_eq, abs_le]
  · norm_num [Fin.forall_fin_two, (equations _).1, (equations _).2,
      step, matrix, Fin.sum_univ_two, Real.norm_eq_abs, abs_div]

/-- The solution is exactly on the switch. The whole-tube differentiability
assumption of the smooth validation theorem fails there. -/
theorem at_switch :
    (0 : State) ∈ tube center radius ∧ residual 0 = 0 ∧
      ¬ DifferentiableWithinAt ℝ residual (tube center radius) 0 := by
  let line := fun t : ℝ => t • (![0, 1] : State)
  have line_mem : MapsTo line (Icc (-1) 1) (tube center radius) := by
    intro t ht
    norm_num [tube, Fin.forall_fin_two, line, center, radius, Real.dist_eq, abs_le]
    constructor <;> linarith only [ht.1, ht.2]
  have origin : line 0 = 0 := zero_smul _ _
  refine ⟨origin ▸ line_mem (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num), ?_, ?_⟩
  · simp [residual, contact, Fintype.sum_unique]
  intro h
  have dh : HasFDerivWithinAt residual (fderivWithin ℝ residual (tube center radius) 0)
      (tube center radius) (line 0) := origin.symm ▸ h.hasFDerivWithinAt
  have dl : HasDerivWithinAt line (![0, 1] : State) (Icc (-1) 1) 0 := by
    simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const (![0, 1] : State)).hasDerivWithinAt
      (s := Icc (-1) 1)
  let p : State →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let f := p ∘ residual ∘ line
  have df := p.hasFDerivAt.comp_hasDerivWithinAt 0 (dh.comp_hasDerivWithinAt 0 dl line_mem)
  have formula (t : ℝ) : f t = max 0 t * (-2) := by
    simp [f, p, residual, contact, base, gap, load, line, Fintype.sum_unique]
  have left : HasDerivWithinAt f 0 (Icc (-1) 0) 0 := by
    refine (hasDerivWithinAt_const 0 _ (0 : ℝ)).congr ?_ (by simp [formula])
    exact fun t ht => by simp [formula, max_eq_left ht.2]
  have right : HasDerivWithinAt f (1 * (-2)) (Icc 0 1) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).mul_const (-2)).hasDerivWithinAt.congr ?_ (by simp [formula])
    exact fun t ht => by rw [formula, max_eq_right ht.1]
  have hl : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 0) 0 :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have hr : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have impossible := (hl.eq_deriv _ left (df.mono (Icc_subset_Icc le_rfl zero_le_one))).trans
    (hr.eq_deriv _ (df.mono (Icc_subset_Icc (by norm_num) le_rfl)) right)
  norm_num at impossible

end Feedback
end Kasumi.Evolve.Switching

#print axioms Kasumi.Evolve.Switching.segment_bound
#print axioms Kasumi.Evolve.Switching.influence_of_cover
#print axioms Kasumi.Evolve.Switching.influence_of_derivatives
#print axioms Kasumi.Evolve.Switching.validate
#print axioms Kasumi.Evolve.Switching.region_closed
#print axioms Kasumi.Evolve.Switching.region_convex
#print axioms Kasumi.Evolve.Switching.region_cover
#print axioms Kasumi.Evolve.Switching.contact_derivative
#print axioms Kasumi.Evolve.Switching.contact_rows
#print axioms Kasumi.Evolve.Switching.validate_contact
#print axioms Kasumi.Evolve.Switching.Feedback.equations
#print axioms Kasumi.Evolve.Switching.Feedback.gains
#print axioms Kasumi.Evolve.Switching.Feedback.rows
#print axioms Kasumi.Evolve.Switching.Feedback.validated
#print axioms Kasumi.Evolve.Switching.Feedback.refinement
#print axioms Kasumi.Evolve.Switching.Feedback.at_switch
