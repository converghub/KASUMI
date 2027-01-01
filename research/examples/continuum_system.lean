import continuum_limit

/-!
Existence, physical uniqueness, and stable approximation in one admissible
class for all the bulk, face and extra rows of Validation.Problem.
-/
noncomputable section
namespace Kasumi.Continuum
open Set Metric Filter Topology TestSet General Coupled Validation

variable {B ι : Type*} [MetricSpace B] {S : Set B} {R : B → ι → ℝ}

/-- A bound on diameters is stronger than the finite covers required for
existence. No compact embedding is needed when the bound is available. -/
theorem singleton_covers (hf : Feasible S R) (hd : Resolves S R id) :
    FiniteCovers S R := by
  intro d h
  obtain ⟨q,hq⟩ := hd d h
  obtain ⟨y,hy⟩ := hf q
  exact ⟨q,{y},fun x hx => ⟨y,Finset.mem_singleton_self _,hq x hx y hy⟩⟩

/-- A rejected active site stays rejected near this candidate. Values of
the unmasked residual outside the active set are immaterial. -/
theorem masked {A : Set B} {f g : B → ℝ} (ho : IsOpen A) (hc : ContinuousOn f A)
    (ha : ∀ x ∈ A, g x = f x) (hn : ∀ x ∉ A, g x = 0) (t : ℝ) (ht : 0 < t) :
    IsClosed {x | |g x| ≤ t} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h : t < |g x| := lt_of_not_ge hx
  have hx' : x ∈ A := by
    by_contra e
    rw [hn x e,abs_zero] at h
    exact (not_lt.mpr ht.le) h
  rw [ha x hx'] at h
  have c := (hc.continuousAt (ho.mem_nhds hx')).abs
  filter_upwards [ho.mem_nhds hx', c.eventually (lt_mem_nhds h)] with y hy he
  change ¬ |g y| ≤ t
  rw [ha y hy]
  exact not_le_of_gt he

variable {C E I J : Type*} [MeasurableSpace E] [Fintype I]
  {P : Problem B C E I J}

/-- Interior cells and interface coordinates may depend on the trial
state. Only persistence of active coordinates and continuity there enter
this sufficient condition. It allows discontinuous zero-extensions. -/
structure MovingTests (P : Problem B C E I J) : Prop where
  cell : ∀ c z, IsOpen {x | z ∈ (P.sites x).bulk c}
  front : ∀ z, IsOpen {x | z ∈ (P.sites x).sheet}
  body : ∀ c z i, ContinuousOn (fun x => bulkValue (P.field x) c z i)
    {x | z ∈ (P.sites x).bulk c}
  face : ∀ z i r, ContinuousOn (fun x => faceValue ((P.field x).face z i) r)
    {x | z ∈ (P.sites x).sheet}
  extra : ∀ i, Continuous (fun x => P.extra x i)

theorem moving_limit (h : MovingTests P) : ClosedLimit S P.residual := by
  apply closed_by_rows
  rintro ((⟨c,z,r⟩|⟨z,i,r⟩)|j) t ht
  · exact masked (h.cell c z) (h.body c z r)
      (fun x hx => rows_body (P.field x) (s := P.sites x) (c := c) (x := z) hx r)
      (fun x hx => rows_body_off (P.field x) (s := P.sites x) (c := c) (x := z) hx r) t ht
  · exact masked (h.front z) (h.face z i r)
      (fun x hx => rows_face (P.field x) (s := P.sites x) (z := z) hx i r)
      (fun x hx => rows_face_off (P.field x) (s := P.sites x) (z := z) hx i r) t ht
  · exact isClosed_le (h.extra j).abs continuous_const

variable [Fintype C]

/-- No equation or vanishing residual is required of a trial. The geometry,
density, regularity and site hypotheses must hold over the declared class. -/
structure Admissible (S : Set B) (P : Problem B C E I J) : Prop where
  domain : ∀ x ∈ S, Domain (P.field x) (P.sites x)
  visible : ∀ x ∈ S, Visible (P.field x) (P.sites x)

omit [MetricSpace B] in
theorem rows_exact (h : Admissible S P) {x : B} (hx : x ∈ S) :
    P.Exact x ↔ P.residual x = 0 :=
  exact_iff (h.domain x hx) (h.visible x hx)

theorem exists_iff (h : Admissible S P) (b : Confined S P.residual) :
    (∃ x ∈ S, P.Exact x) ↔ Feasible S P.residual := by
  rw [← root_iff b]
  exact exists_congr fun _ => and_congr_right (rows_exact h)

theorem unique_observation {V : Type*} [MetricSpace V] {v : B → V}
    (h : Admissible S P) (b : Confined S P.residual) (hv : Continuous v) :
    (∃ x ∈ S, P.Exact x ∧ ∀ y ∈ S, P.Exact y → v y = v x) ↔
      Feasible S P.residual ∧ Resolves S P.residual v := by
  rw [← exists_iff h b,← agreement b hv]
  constructor
  · rintro ⟨x,hx,he,hu⟩
    exact ⟨⟨x,hx,he⟩,fun y hy e z hz f =>
      (hu y hy ((rows_exact h hy).mpr e)).trans (hu z hz ((rows_exact h hz).mpr f)).symm⟩
  rintro ⟨⟨x,hx,he⟩,hu⟩
  exact ⟨x,hx,he,fun y hy e =>
    hu y hy ((rows_exact h hy).mp e) x hx ((rows_exact h hx).mp he)⟩

theorem unique_iff (h : Admissible S P) (b : Confined S P.residual) :
    (∃! x, x ∈ S ∧ P.Exact x) ↔
      Feasible S P.residual ∧ Resolves S P.residual id := by
  rw [← unique_observation h b continuous_id]
  exact ⟨fun ⟨x,⟨hx,he⟩,hu⟩ => ⟨x,hx,he,fun y hy f => hu y ⟨hy,f⟩⟩,
    fun ⟨x,hx,he,hu⟩ => ⟨x,⟨hx,he⟩,fun y hy => hu y hy.1 hy.2⟩⟩


omit [MetricSpace B] in
/-- Pointwise residual convergence of a single refinement sequence suffices
for simultaneous finite feasibility. Uniformity over the rows is unnecessary. -/
theorem refinement {u : ℕ → B} (hs : ∀ᶠ n in atTop, u n ∈ S)
    (hr : ∀ i, Tendsto (fun n => R (u n) i) atTop (𝓝 0)) (q : TestSet ι) :
    ∀ᶠ n in atTop, u n ∈ S ∩ keep R q := by
  refine hs.and ((eventually_all_finset q.rows).mpr fun i _ => ?_)
  filter_upwards [Metric.tendsto_nhds.mp (hr i) q.tol q.pos] with n hn
  simpa only [Real.dist_eq,sub_zero] using hn.le

/-- The formulation uses no exact state as input, and no compactness
assumption on a ball of functions. It also certifies any other sequence
that eventually passes the same tests. -/
theorem solve_refinements {u : ℕ → B} (h : Admissible S P)
    (hs : IsComplete S) (hc : ClosedLimit S P.residual)
    (hd : Resolves S P.residual id)
    (hu : ∀ᶠ n in atTop, u n ∈ S)
    (hr : ∀ i, Tendsto (fun n => P.residual (u n) i) atTop (𝓝 0)) :
    ∃ x ∈ S, P.Exact x ∧ (∀ y ∈ S, P.Exact y → y = x) ∧
      Tendsto u atTop (𝓝 x) ∧
      ∀ d > 0, ∃ q, ∀ y ∈ S ∩ keep P.residual q, dist y x < d := by
  have hf : Feasible S P.residual := fun q =>
    let ⟨n,hn⟩ := (refinement hu hr q).exists
    ⟨u n,hn⟩
  obtain ⟨x,⟨hx,he⟩,hy⟩ :=
    (unique_iff h ⟨hs,hc,singleton_covers hf hd⟩).mpr ⟨hf,hd⟩
  have ht (d : ℝ) (hp : 0 < d) :
      ∃ q, ∀ y ∈ S ∩ keep P.residual q, dist y x < d := by
    obtain ⟨q,hq⟩ := hd d hp
    exact ⟨q,fun y hm => hq y hm x ⟨hx,keep_zero ((rows_exact h hx).mp he) q⟩⟩
  refine ⟨x,hx,he,fun y ha hb => hy y ⟨ha,hb⟩,Metric.tendsto_nhds.mpr ?_,ht⟩
  intro d hp
  obtain ⟨q,hq⟩ := ht d hp
  exact (refinement hu hr q).mono fun n hn => hq (u n) hn

/-- Sharp non-strict upper bounds require arbitrary positive slack in the
finite tests. This equivalence alone does not imply existence. -/
theorem error_iff (h : Admissible S P) (b : Confined S P.residual)
    {cost : B → ℝ} (hc : Continuous cost) (r : ℝ) :
    (∀ x ∈ S, P.Exact x → cost x ≤ r) ↔
      ∀ d : ℝ, 0 < d → ∃ q, ∀ x ∈ S ∩ keep P.residual q, cost x < r+d := by
  constructor
  · intro ha d hd
    apply (open_target b (isOpen_lt hc (continuous_const (y := r+d)))).mp
    intro x hx he
    exact (ha x hx ((rows_exact h hx).mpr he)).trans_lt (lt_add_of_pos_right _ hd)
  intro ha x hx he
  apply le_of_forall_pos_lt_add
  intro d hd
  obtain ⟨q,hq⟩ := ha d hd
  exact hq x ⟨hx,keep_zero ((rows_exact h hx).mp he) q⟩

/-- Failure of existence has a finite obstruction under the cover hypotheses. -/
theorem incompatible (h : Admissible S P) (b : Confined S P.residual) :
    (¬ ∃ x ∈ S, P.Exact x) ↔ ∃ q : TestSet (Row C E I ⊕ J), ∀ x ∈ S, ∃ i ∈ q.rows, q.tol < |P.residual x i| := by
  rw [exists_iff h b]
  simp only [Feasible,Set.Nonempty,keep,mem_inter_iff,mem_setOf_eq]
  push_neg
  rfl

end Kasumi.Continuum
end

#print axioms Kasumi.Continuum.singleton_covers
#print axioms Kasumi.Continuum.masked
#print axioms Kasumi.Continuum.moving_limit
#print axioms Kasumi.Continuum.rows_exact
#print axioms Kasumi.Continuum.exists_iff
#print axioms Kasumi.Continuum.unique_observation
#print axioms Kasumi.Continuum.unique_iff
#print axioms Kasumi.Continuum.refinement
#print axioms Kasumi.Continuum.solve_refinements
#print axioms Kasumi.Continuum.error_iff
#print axioms Kasumi.Continuum.incompatible
