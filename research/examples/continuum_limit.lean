import validation

/-! Finite residual tests for the continuum equations. The row set can be
uncountable, including interface sites, entropy comparisons and boundary data. -/
noncomputable section
namespace Kasumi.Continuum
open Set

structure TestSet (ι : Type*) where
  rows : Finset ι
  tol : ℝ
  pos : 0 < tol

namespace TestSet
variable {ι B : Type*}

def empty (ι : Type*) : TestSet ι := ⟨∅, 1, one_pos⟩

instance : Nonempty (TestSet ι) := ⟨empty ι⟩

def keep (R : B → ι → ℝ) (q : TestSet ι) : Set B :=
  {x | ∀ i ∈ q.rows, |R x i| ≤ q.tol}

def combine (p q : TestSet ι) : TestSet ι := by
  classical
  exact ⟨p.rows ∪ q.rows, min p.tol q.tol, lt_min p.pos q.pos⟩

theorem both (R : B → ι → ℝ) (p q : TestSet ι) :
    keep R (combine p q) ⊆ keep R p ∩ keep R q := by
  classical
  intro x hx
  exact ⟨fun i hi => (hx i (Finset.mem_union.mpr (.inl hi))).trans (min_le_left _ _),
    fun i hi => (hx i (Finset.mem_union.mpr (.inr hi))).trans (min_le_right _ _)⟩

theorem keep_zero {R : B → ι → ℝ} {x : B} (h : R x = 0) (q : TestSet ι) :
    x ∈ keep R q := by
  intro i _
  rw [h,Pi.zero_apply,abs_zero]
  exact q.pos.le

theorem all_tests {R : B → ι → ℝ} {x : B} :
    (∀ q, x ∈ keep R q) ↔ R x = 0 := by
  refine ⟨fun h => ?_,keep_zero⟩
  funext i
  change R x i = 0
  by_contra hn
  have hp := abs_pos.mpr hn
  have e := h ⟨{i}, |R x i|/2, half_pos hp⟩ i (Finset.mem_singleton_self i)
  exact (not_le.mpr (half_lt_self hp)) e

end TestSet

open TestSet

variable {B ι : Type*} {S : Set B} {R : B → ι → ℝ}

def Feasible (S : Set B) (R : B → ι → ℝ) :=
  ∀ q, (S ∩ keep R q).Nonempty


open Metric Filter Topology
variable [MetricSpace B]

/-- Each requested resolution may use a different finite set of rows.
No single finite test needs to have a compact acceptance region. -/
def FiniteCovers (S : Set B) (R : B → ι → ℝ) :=
  ∀ d : ℝ, 0 < d → ∃ q, ∃ t : Finset B,
    ∀ x ∈ S ∩ keep R q, ∃ y ∈ t, dist x y < d

/-- An inconsistent limit must be excluded by some finite test in
a neighbourhood. A visible mask can move with the unknown field. -/
def ClosedLimit (S : Set B) (R : B → ι → ℝ) :=
  ∀ x ∈ S, (∀ q, x ∈ closure (S ∩ keep R q)) → R x = 0

structure Confined (S : Set B) (R : B → ι → ℝ) : Prop where
  complete : IsComplete S
  closed : ClosedLimit S R
  covers : FiniteCovers S R

theorem closed_by_rows (h : ∀ i, ∀ t > 0, IsClosed {x | |R x i| ≤ t}) :
    ClosedLimit S R := by
  intro x _ hx
  apply all_tests.mp
  intro q i hi
  exact closure_minimal (fun _ hz => hz.2 i hi) (h i _ q.pos) (hx q)

theorem closed_of_continuous (hr : ∀ i, Continuous (fun x => R x i)) :
    ClosedLimit S R :=
  closed_by_rows fun i _ _ => isClosed_le (hr i).abs continuous_const

theorem compact_family (hs : IsCompact S) (hr : ∀ i, Continuous (fun x => R x i)) :
    Confined S R := by
  refine ⟨hs.isComplete,closed_of_continuous hr,fun d hd => ?_⟩
  obtain ⟨t,_,ht,h⟩ := hs.finite_cover_balls hd
  refine ⟨TestSet.empty ι,ht.toFinset,fun x hx => ?_⟩
  obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (h hx.1)
  exact ⟨y,ht.mem_toFinset.mpr hy,m⟩

variable {D : Type*}

/-- All finite tests can be imposed eventually on the same filter. -/
theorem simultaneous (A : TestSet ι → Set D)
    (hd : ∀ p q, A (combine p q) ⊆ A p ∩ A q)
    (hne : ∀ q, (A q).Nonempty) :
    ∃ u : Ultrafilter D, ∀ q, A q ∈ (u : Filter D) := by
  haveI : Nonempty D := ⟨(hne (TestSet.empty ι)).choose⟩
  let F := fun q => 𝓟 (A q)
  have h : Directed (· ≥ ·) F := fun p q => ⟨combine p q,
    principal_mono.mpr fun _ hx => (hd p q hx).1,
    principal_mono.mpr fun _ hx => (hd p q hx).2⟩
  haveI : (iInf F).NeBot := iInf_neBot_of_directed h fun q => principal_neBot_iff.mpr (hne q)
  exact ⟨Ultrafilter.of (iInf F),fun q => Ultrafilter.of_le _
    (mem_iInf_of_mem (f := F) q (mem_principal.mpr (Subset.refl _)))⟩

/-- A finite union in an ultrafilter has a member in the same filter. -/
theorem choose_ball {u : Ultrafilter D} {f : D → B} {t : Finset B} {r : ℝ}
    (h : ∀ᶠ x in (u : Filter D), ∃ y ∈ t, dist (f x) y < r) :
    ∃ y ∈ t, ∀ᶠ x in (u : Filter D), dist (f x) y < r := by
  by_contra! hf
  have he : ∀ᶠ x in (u : Filter D), ∀ y ∈ t, ¬dist (f x) y < r := by
    refine (eventually_all_finset t).mpr fun y hy => ?_
    simpa using hf y hy
  obtain ⟨x,⟨y,hy,hl⟩,ha⟩ := (h.and he).exists
  exact ha y hy hl

theorem limit (h : Confined S R) {u : Ultrafilter D} (f : D → B)
    (ha : ∀ q, ∀ᶠ z in (u : Filter D), f z ∈ S ∩ keep R q) :
    ∃ x ∈ S, R x = 0 ∧ Tendsto f (u : Filter D) (𝓝 x) := by
  have hc : Cauchy (map f (u : Filter D)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun d hd => ?_⟩
    obtain ⟨q,t,ht⟩ := h.covers _ (half_pos hd)
    obtain ⟨y,_,hy⟩ := choose_ball ((ha q).mono fun z hz => ht (f z) hz)
    refine ⟨ball y (d/2),hy,fun a ha b hb => ?_⟩
    exact (dist_triangle_right a b y).trans_lt ((add_lt_add (mem_ball.mp ha)
      (mem_ball.mp hb)).trans_eq (add_halves d))
  obtain ⟨x,hx,hl⟩ := h.complete _ hc
    (tendsto_principal.mpr ((ha (TestSet.empty ι)).mono fun _ hz => hz.1))
  refine ⟨x,hx,h.closed x hx fun q => ?_,hl⟩
  exact isClosed_closure.mem_of_tendsto (show Tendsto f (u : Filter D) (𝓝 x) from hl)
    ((ha q).mono fun _ hz => subset_closure hz)


theorem root_iff (h : Confined S R) :
    (∃ x ∈ S, R x = 0) ↔ Feasible S R := by
  refine ⟨fun ⟨x,hx,h0⟩ q => ⟨x,hx,keep_zero h0 q⟩,fun f => ?_⟩
  obtain ⟨u,hu⟩ := simultaneous (fun q => S ∩ keep R q)
    (fun p q _ hz => ⟨⟨hz.1,(both R p q hz.2).1⟩,hz.1,(both R p q hz.2).2⟩) f
  obtain ⟨x,hx,h0,_⟩ := limit h (u := u) id hu
  exact ⟨x,hx,h0⟩

theorem open_target (h : Confined S R) {U : Set B} (hu : IsOpen U) :
    (∀ x ∈ S, R x = 0 → x ∈ U) ↔ ∃ q, S ∩ keep R q ⊆ U := by
  refine ⟨fun hg => ?_,fun ⟨q,hq⟩ _ hx h0 => hq ⟨hx,keep_zero h0 q⟩⟩
  by_contra hn
  let A := fun q => (S ∩ keep R q) \ U
  have hd (p q) : A (combine p q) ⊆ A p ∩ A q :=
    fun _ hz => ⟨⟨⟨hz.1.1,(both R p q hz.1.2).1⟩,hz.2⟩,⟨hz.1.1,(both R p q hz.1.2).2⟩,hz.2⟩
  obtain ⟨u,hw⟩ := simultaneous A hd fun q => Set.not_subset.mp (fun e => hn ⟨q,e⟩)
  obtain ⟨x,hx,h0,hl⟩ := limit h (u := u) id
    (fun q => mem_of_superset (hw q) fun _ hz => hz.1)
  have e := hu.isClosed_compl.mem_of_tendsto hl
    (mem_of_superset (hw (TestSet.empty ι)) fun _ hz => hz.2)
  exact e (hg x hx h0)

theorem pair_target (h : Confined S R) {U : Set (B × B)} (hu : IsOpen U) :
    (∀ x ∈ S, R x = 0 → ∀ y ∈ S, R y = 0 → (x,y) ∈ U) ↔
      ∃ q, ∀ x ∈ S ∩ keep R q, ∀ y ∈ S ∩ keep R q, (x,y) ∈ U := by
  refine ⟨fun hg => ?_,fun ⟨q,hq⟩ x hx h0 y hy h1 =>
    hq x ⟨hx,keep_zero h0 q⟩ y ⟨hy,keep_zero h1 q⟩⟩
  by_contra! hn
  let A := fun q => ((S ∩ keep R q) ×ˢ (S ∩ keep R q)) \ U
  have hd (p q) : A (combine p q) ⊆ A p ∩ A q := by
    intro z hz
    obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅⟩ := hz
    obtain ⟨a,b⟩ := both R p q h₂
    obtain ⟨c,d⟩ := both R p q h₄
    exact ⟨⟨⟨⟨h₁,a⟩,h₃,c⟩,h₅⟩,⟨⟨h₁,b⟩,h₃,d⟩,h₅⟩
  have ne (q) : (A q).Nonempty := by
    obtain ⟨x,hx,y,hy,f⟩ := hn q
    exact ⟨(x,y),⟨hx,hy⟩,f⟩
  obtain ⟨u,hw⟩ := simultaneous A hd ne
  obtain ⟨x,hx,h0,hl⟩ := limit h (u := u) Prod.fst
    (fun q => mem_of_superset (hw q) fun _ hz => hz.1.1)
  obtain ⟨y,hy,h1,hm⟩ := limit h (u := u) Prod.snd
    (fun q => mem_of_superset (hw q) fun _ hz => hz.1.2)
  have e := hu.isClosed_compl.mem_of_tendsto (hl.prodMk_nhds hm)
    (mem_of_superset (hw (TestSet.empty ι)) fun _ hz => hz.2)
  exact e (hg x hx h0 y hy h1)

variable {V : Type*} [MetricSpace V]

def Resolves (S : Set B) (R : B → ι → ℝ) (v : B → V) :=
  ∀ d : ℝ, 0 < d → ∃ q, ∀ x ∈ S ∩ keep R q, ∀ y ∈ S ∩ keep R q, dist (v x) (v y) < d

theorem agreement (h : Confined S R) {v : B → V} (hv : Continuous v) :
    (∀ x ∈ S, R x = 0 → ∀ y ∈ S, R y = 0 → v x = v y) ↔ Resolves S R v := by
  constructor
  · intro ha d hd
    have ho : IsOpen {z : B × B | dist (v z.1) (v z.2) < d} :=
      isOpen_lt ((hv.comp continuous_fst).dist (hv.comp continuous_snd)) continuous_const
    apply (pair_target h ho).mp
    intro x hx h0 y hy h1
    change dist (v x) (v y) < d
    rwa [ha x hx h0 y hy h1,dist_self]
  intro ha x hx h0 y hy h1
  by_contra hn
  obtain ⟨q,hq⟩ := ha _ (dist_pos.mpr hn)
  exact lt_irrefl _ (hq x ⟨hx,keep_zero h0 q⟩ y ⟨hy,keep_zero h1 q⟩)

end Kasumi.Continuum
end
#print axioms Kasumi.Continuum.TestSet.both
#print axioms Kasumi.Continuum.TestSet.keep_zero
#print axioms Kasumi.Continuum.TestSet.all_tests
#print axioms Kasumi.Continuum.closed_by_rows
#print axioms Kasumi.Continuum.closed_of_continuous
#print axioms Kasumi.Continuum.simultaneous
#print axioms Kasumi.Continuum.choose_ball
#print axioms Kasumi.Continuum.limit
#print axioms Kasumi.Continuum.compact_family
#print axioms Kasumi.Continuum.open_target
#print axioms Kasumi.Continuum.root_iff
#print axioms Kasumi.Continuum.pair_target
#print axioms Kasumi.Continuum.agreement
