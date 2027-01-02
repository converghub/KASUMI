import GeneralConservative
import GeneralBulkBounds
import trace_residual
import switching_result

/-! A conditional validation theorem on the three-dimensional space-time cells
of General.Flow. The equations are indexed by *all* locations. Each face is
tested in its own mode. The external rows may prescribe initial and boundary
traces or additional constitutive relations. -/
noncomputable section
namespace Kasumi.General.Validation
open Coupled Evolve MeasureTheory Set
open scoped Classical

variable {C S I D : Type} [MeasurableSpace S] [Fintype C] [Fintype I]

/-- Every conservative component including all nine deformation equations. -/
theorem point_laws {p : Bulk.Point} (reg : p.Regular)
    (density : 0 < p.field.ρ p.site) (h : ∀ j, p.residuals j = 0) :
    p.Laws := by
  refine ⟨reg, density, h (.inr (.inr (.inl ()))), ?_, ?_, ?_, ?_⟩
  · exact fun i => sub_eq_zero.mp (h (.inr (.inl i)))
  · exact sub_eq_zero.mp (h (.inl ()))
  · exact fun a => h (.inr (.inr (.inr (.inr a))))
  · exact fun i a => h (.inr (.inr (.inr (.inl (i,a)))))

inductive Index (C S I D : Type) where
  | bulk (c : C) (x : X) (i : I) (j : Bulk.Equation)
  | visc (c : C) (x : X) (i : I)
  | pair (c : C) (x : X) (i k : I) (a : Axis)
  | drag (c : C) (x : X) (i k : I)
  | power (c : C) (x : X)
  | face (s : S) (i : I)
  | column (s : S) (i : I) (a : Axis)
  | matrix (s : S) (i : I) (j a : Axis)
  | data (l : D)

variable (p : Flow C S I) (read : Flow C S I → D → ℝ) (target : D → ℝ)

omit [Fintype C] in
def defect : Index C S I D → ℝ
  | .bulk c x i j => if x ∈ p.geo.cell c then (p.atPoint c x i).residuals j else 0
  | .visc c x i => if x ∈ p.geo.cell c then min 0 (p.atPoint c x i).viscous else 0
  | .pair c x i k a => if x ∈ p.geo.cell c then
      p.transfer c x i k a + p.transfer c x k i a else 0
  | .drag c x i k => if x ∈ p.geo.cell c then
      min 0 (workAt (p.transfer c x) (fun j => (p.atPoint c x j).velocity) i k) else 0
  | .power c x => if x ∈ p.geo.cell c then ∑ i, p.input c x i else 0
  | .face s i => (p.face s i).traceDefect
  | .column s i a => p.geo.jump (p.current i (fun f => f.column a)) s
  | .matrix s i j a => p.geo.jump (p.current i (fun f => f.evolution j a)) s
  | .data l => read p l - target l

/-- Geometric and constitutive prerequisites, separate from balance equations. -/
structure Domain : Prop where
  variation : Variation p.geo
  measurable : ∀ c, MeasurableSet (p.geo.cell c)
  cover : ∀ᵐ x ∂volume.restrict p.geo.zone, ∃! c, x ∈ p.geo.cell c
  smooth : RegularCurrents p
  regular : ∀ c, ∀ x ∈ p.geo.cell c, ∀ i, (p.atPoint c x i).Regular
  positive : ∀ c, ∀ x ∈ p.geo.cell c, ∀ i, 0 < (p.field c i).ρ x
  traces : ∀ s i, (p.face s i).traceDomain

variable {p read target}

theorem assemble (hp : Domain p) (h : ∀ j, defect p read target j = 0) :
    Solution p ∧ Compatible p ∧ read p = target := by
  refine ⟨⟨hp.variation, hp.cover, hp.smooth, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro c
    filter_upwards [ae_restrict_mem (hp.measurable c)] with x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      apply point_laws (hp.regular c x hx i) (hp.positive c x hx i)
      intro j
      simpa only [defect, if_pos hx] using h (.bulk c x i j)
    · intro i
      apply min_eq_left_iff.mp
      simpa only [defect, if_pos hx] using h (.visc c x i)
    · intro i l a
      apply eq_neg_of_add_eq_zero_left
      simpa only [defect, if_pos hx] using h (.pair c x i l a)
    · intro i l
      apply min_eq_left_iff.mp
      simpa only [defect, if_pos hx] using h (.drag c x i l)
    · simpa only [defect, if_pos hx] using h (.power c x)
  · exact Filter.Eventually.of_forall fun s i =>
      (Face.Pair.trace_iff (hp.traces s i)).mp (h (.face s i))
  · exact fun i a => Filter.Eventually.of_forall fun s => h (.column s i a)
  · exact fun i j a => Filter.Eventually.of_forall fun s => h (.matrix s i j a)
  · exact funext fun l => sub_eq_zero.mp (h (.data l))



/-- Conservation and the signed budget for every admissible test, using
the *same* solution and traces for all channels and readouts. -/
def Balances (q : Flow C S I) : Prop :=
  ∀ φ : Scalar, Test q.geo.zone φ → FiniteHeat q φ →
    WeakSystem q φ ∧ ∀ d : Readouts,
      (∑ i, q.eight φ d i) = d.stopped + q.outflow φ - q.reversible φ ∧
      ((∀ x, 0 ≤ φ x) → ∀ i, physical i → 0 ≤ q.eight φ d i)

variable {K L : Type} [Fintype K] {V : K → Type} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
  {c : ∀ i, V i} {r : K → ℝ} {A : K → K → ℝ} {P : L → Set (∀ i, V i)}
  {R : (∀ i, V i) → (∀ i, V i)} {flow : (∀ i, V i) → Flow C S I}

/-- Component bounds for the full physical residual in a validated chart.
The probes must separate points. A row may control many probes, which
accommodates a sum of absolute face residuals without discarding signs. No solution or balance equation is assumed.
Uniqueness is for chart coordinates solving all rows in this tube. -/
theorem validate
    (hp : ∀ x ∈ tube c r, Domain (flow x))
    {H : Type} (probes : H → (∀ i, V i) →L[ℝ] ℝ)
    (separates : ∀ y, (∀ j, probes j y = 0) → y = 0)
    (row : H → Index C S I D) (scale : Index C S I D → ℝ) (weight : H → ℝ)
    (physics : ∀ x ∈ tube c r, ∀ j, |defect (flow x) read target j| ≤ scale j * ‖R x‖)
    (capture : ∀ x ∈ tube c r, ∀ j,
      |probes j (R x)| ≤ weight j * |defect (flow x) read target (row j)|)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i j, 0 ≤ A i j)
    (lf : LocallyFinite P) (cl : ∀ l, IsClosed (P l)) (cp : ∀ l, Convex ℝ (P l))
    (cover : ∀ x ∈ tube c r, ∃ l, x ∈ P l)
    {J : L → (∀ i, V i) → (∀ i, V i) →L[ℝ] (∀ i, V i)}
    (hd : ∀ l, ∀ x ∈ tube c r ∩ P l, HasFDerivWithinAt R (J l x) (tube c r ∩ P l) x)
    (rows : ∀ l, ∀ x ∈ tube c r ∩ P l, ∀ v : (∀ i, V i), ∀ i,
      ‖v i - J l x v i‖ ≤ step A (fun j => ‖v j‖) i)
    (hdef : ∀ i, ‖R c i‖ + step A r i ≤ r i)
    {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hg : ∀ i, gain A n i ≤ k) :
    ∃ u ∈ tube c r, (∀ j, defect (flow u) read target j = 0) ∧
      Solution (flow u) ∧ Compatible (flow u) ∧ read (flow u) = target ∧
      Balances (flow u) ∧
      (∀ v ∈ tube c r, (∀ j, defect (flow v) read target j = 0) → v = u) ∧
      ∀ z ∈ tube c r, ∀ b : K → ℝ, (∀ i, ‖R z i‖ + step A b i ≤ b i) →
        u ∈ tube z b := by
  obtain ⟨u, hu, hz, unique, bound⟩ :=
    Evolve.Switching.validate (R := R) (B := ContinuousLinearMap.id ℝ (∀ i, V i))
      hr ha (fun _ _ h => h) lf cl cp cover hd rows hdef hk0 hk hg
  have allzero (j) : defect (flow u) read target j = 0 :=
    abs_nonpos_iff.mp (by simpa only [hz, norm_zero, mul_zero] using physics u hu j)
  obtain ⟨hs, hc, ht⟩ := assemble (hp u hu) allzero
  refine ⟨u, hu, allzero, hs, hc, ht, ?_, ?_, bound⟩
  · intro φ t q
    exact ⟨weak_system hs hc t q, fun d =>
      ⟨eight_balance hs t q d, fun h i hi => physical_sign hs h d i hi⟩⟩
  · intro v hv hv0
    apply unique v hv
    apply separates
    intro j
    apply abs_nonpos_iff.mp
    simpa only [hv0, abs_zero, mul_zero] using capture v hv j


omit [∀ i, CompleteSpace (V i)] in
/-- A scalar observable may switch formula across contacts. Bound its error
from branch derivatives, without a global derivative or crossing schedule. -/
theorem observe {f : (∀ i, V i) → ℝ} {w b : K → ℝ}
    {u z : ∀ i, V i} (hu : u ∈ tube c r) (hz : z ∈ tube c r) (hb : u ∈ tube z b)
    (lf : LocallyFinite P) (cl : ∀ l, IsClosed (P l)) (cp : ∀ l, Convex ℝ (P l))
    (cover : ∀ x ∈ tube c r, ∃ l, x ∈ P l)
    {J : L → (∀ i, V i) → (∀ i, V i) →L[ℝ] ℝ}
    (hd : ∀ l, ∀ x ∈ tube c r ∩ P l, HasFDerivWithinAt f (J l x) (tube c r ∩ P l) x)
    (hw : ∀ i, 0 ≤ w i)
    (rows : ∀ l, ∀ x ∈ tube c r ∩ P l, ∀ v : (∀ i, V i),
      ‖J l x v‖ ≤ ∑ i, w i * ‖v i‖) :
    |f u - f z| ≤ ∑ i, w i * b i := by
  have bound (l) (x) (hx : x ∈ tube c r ∩ P l) (y) (hy : y ∈ tube c r ∩ P l) :
      dist (f x) (f y) ≤ ∑ i, w i * dist (x i) (y i) := by
    let g := (AffineMap.lineMap y x : ℝ → (∀ i, V i))
    have seg : MapsTo g (Icc 0 1) (tube c r ∩ P l) :=
      ((tube_convex c r).inter (cp l)).mapsTo_lineMap hy hx
    have d (t) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivWithinAt (f ∘ g) (J l (g t) (x - y)) (Icc 0 1) t :=
      (hd l (g t) (seg ht)).comp_hasDerivWithinAt t
        (show HasDerivWithinAt g (x-y) (Icc 0 1) t from AffineMap.hasDerivWithinAt_lineMap) seg
    have e (t) (ht : t ∈ Ico (0:ℝ) 1) :=
      rows l (g t) (seg (Ico_subset_Icc_self ht)) (x-y)
    simpa [g, dist_eq_norm] using norm_image_sub_le_of_norm_deriv_le_segment_01' d e
  let g := (AffineMap.lineMap u z : ℝ → (∀ i, V i))
  have seg : MapsTo g (Icc 0 1) (tube c r) := (tube_convex c r).mapsTo_lineMap hu hz
  have cg : Continuous g := (lipschitzWith_lineMap u z).continuous
  suffices dist (f (g 0)) (f (g 1)) ≤ ∑ i, w i * b i by simpa [g, Real.dist_eq] using this
  apply Evolve.Switching.segment_bound (f := fun t => f (g t))
  intro s hs
  have near := (cg.tendsto s).eventually (lf.eventually_subset cl (g s))
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with t ht hst
  obtain ⟨l, hl⟩ := cover (g t) (seg ht)
  apply (bound l (g t) ⟨seg ht, hl⟩ (g s) ⟨seg hs, hst hl⟩).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have scale : dist (g t i) (g s i) = dist t s * dist (u i) (z i) :=
    dist_lineMap_lineMap (u i) (z i) t s
  rw [scale, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb i) (hw i)) dist_nonneg

#print axioms Kasumi.General.Validation.observe

omit [∀ i, CompleteSpace (V i)] in
/-- Include certified errors in the evaluation of the trial observable.
In particular, the first five rows bound each physical heating separately.
The readout stages are fixed across the tube. -/
theorem eight_bounds (φ : Scalar) (d : Readouts) (printed rounding : Fin 8 → ℝ)
    {w : Fin 8 → K → ℝ} {b : K → ℝ} {u z : ∀ i, V i}
    (hu : u ∈ tube c r) (hz : z ∈ tube c r) (hb : u ∈ tube z b)
    (lf : LocallyFinite P) (cl : ∀ l, IsClosed (P l)) (cp : ∀ l, Convex ℝ (P l))
    (cover : ∀ x ∈ tube c r, ∃ l, x ∈ P l)
    {J : Fin 8 → L → (∀ i, V i) → (∀ i, V i) →L[ℝ] ℝ}
    (hd : ∀ a l, ∀ x ∈ tube c r ∩ P l, HasFDerivWithinAt
      (fun v => (flow v).eight φ d a) (J a l x) (tube c r ∩ P l) x)
    (hw : ∀ a i, 0 ≤ w a i)
    (rows : ∀ a l, ∀ x ∈ tube c r ∩ P l, ∀ v : (∀ i, V i),
      ‖J a l x v‖ ≤ ∑ i, w a i * ‖v i‖)
    (he : ∀ a, |(flow z).eight φ d a - printed a| ≤ rounding a) :
    ∀ a, |(flow u).eight φ d a - printed a| ≤ (∑ i, w a i * b i) + rounding a := by
  intro a
  exact (abs_sub_le _ ((flow z).eight φ d a) _).trans (add_le_add
    (observe hu hz hb lf cl cp cover (hd a) (hw a) (rows a)) (he a))

#print axioms Kasumi.General.Validation.eight_bounds

#print axioms Kasumi.General.Validation.point_laws
#print axioms Kasumi.General.Validation.assemble
#print axioms Kasumi.General.Validation.validate

end Kasumi.General.Validation
