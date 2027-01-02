import medium_tail_projection
import medium_tail_gap

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {ι : Type*} {e : ι → H} {s : Finset ι} {S : System H} {U G D : ℝ}

/-- Only the four families of observations need to resolve blind tests. -/
structure Resolution (S : System H) (e : ι → H) (s : Finset ι) (U G D : ℝ) : Prop where
  disp : ∀ w, Blind e s w → ∀ x ∈ S.b.region, ∀ i, |displ S.L w x i| ≤ U * ‖w‖
  grad : ∀ w, Blind e s w → ∀ x ∈ S.b.region, ∀ i j, |Medium.grad S.L w x i j| ≤ G * ‖w‖
  inlet : ∀ w, Blind e s w → ∀ x ∈ S.inlet.K, |⟪S.inlet.probe x,w⟫| ≤ D * ‖w‖
  ports : ∀ w, Blind e s w → ∀ k, ∀ x ∈ (S.ports k).K, |⟪(S.ports k).probe x,w⟫| ≤ D * ‖w‖

theorem resolution_of_missing (he : Orthonormal ℝ e)
    (hu : ∀ x ∈ S.b.region, ∀ i, missing e s (S.L.e i x) ≤ U)
    (hg : ∀ x ∈ S.b.region, ∀ i j, missing e s (basis S.L x i j) ≤ G)
    (hi : ∀ x ∈ S.inlet.K, missing e s (S.inlet.probe x) ≤ D)
    (hp : ∀ k, ∀ x ∈ (S.ports k).K, missing e s ((S.ports k).probe x) ≤ D) :
    Resolution S e s U G D := by
  have step {w : H} (hw : Blind e s w) {a : H} {B : ℝ} (h : missing e s a ≤ B) :
      |⟪a,w⟫| ≤ B * ‖w‖ :=
    (blind_bound he hw a).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  exact ⟨fun _ hw x hx i => step hw (hu x hx i),
    fun _ hw x hx i j => step hw (hg x hx i j), fun _ hw x hx => step hw (hi x hx),
    fun _ hw k x hx => step hw (hp k x hx)⟩

def cost (S : System H) (y d : State H) (U G D : ℝ) :=
  U * massSize S d.2.1 + G * stressSize S y.1 + D * portSize S y

def squares (S : System H) (e : ι → H) (s : Finset ι) (y d : State H) :=
  ∑ i ∈ s, (bilinear S.inertia d.2.1 (e i) + work S.L S.b y.1 (e i) -
      ⟪applied S y.2.1 y.2.2,e i⟫)^2

variable [CompleteSpace H]

theorem test_tail (he : Orthonormal ℝ e) (res : Resolution S e s U G D)
    {y d : State H} (hy : y ∈ valid S)
    (ha : ∀ w, Blind e s w → ⟪d.2.1,w⟫ = 0)
    {τ : ℝ} (ht : 0 ≤ τ) (hc : cost S y d U G D ≤ τ) :
    ‖omission e s (residualVector S y d)‖ ≤ τ := by
  apply omission_le he ht
  intro w hw
  apply (unseen_ports hy (ha w hw) (res.disp w hw) (res.grad w hw)
    (res.inlet w hw) (res.ports w hw)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  unfold cost
  exact le_of_eq (by ring)

structure Checks (S : System H) (e : ι → H) (s : Finset ι) (y d : State H)
    (U G D ε : ℝ) : Prop where
  retained : ∀ w, Blind e s w → ⟪d.2.1,w⟫ = 0
  kinematics : dist d.1 y.2.1 ≤ ε
  book : dist d.2.2 (changes S y.2.1 y.2.2) ≤ ε
  momentum : ∃ τ ≥ 0, cost S y d U G D ≤ τ ∧
    squares S e s y d + τ^2 ≤ (S.inertia.c * ε)^2

theorem projected_defect (he : Orthonormal ℝ e) (res : Resolution S e s U G D)
    {y d : State H} {ε : ℝ} (hy : y ∈ valid S) (h : Checks S e s y d U G D ε) :
    Defect S y d ε := by
  obtain ⟨_,ht,hc,hs⟩ := h.momentum
  exact defect_of_projection S hy h.kinematics h.book he s (test_tail he res hy h.retained ht hc) hs

theorem spatial_bound (he : Orthonormal ℝ e) (res : Resolution S e s U G D)
    {T R C ε δ : ℝ} {q v : H} {K : ℝ≥0} {y d : ℝ → State H}
    (hT : 0 ≤ T) (hr : 0 < R) (hb : Bound S.L S.b.region C)
    (hv : trialTube y T R ⊆ valid S) (hl : LipschitzOnWith K (field S) (trialTube y T R))
    (hcont : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (d t) (Ici t) t)
    (hc : ∀ t ∈ Ico 0 T, Checks S e s (y t) (d t) U G D ε)
    (hi : dist (start q v) (y 0) ≤ δ) (hε : 0 ≤ ε) (hR : gronwallBound δ K ε T ≤ R) :
    ∃ x, Weak S q v T x ∧ ∀ t ∈ Icc 0 T,
      Enclosed S (x t) (y t) C (gronwallBound δ K ε t) ∧
      (InvertibleOnGood S.L S.b → FrontMatch S (x t) (y t) (C*gronwallBound δ K ε t)) := by
  have good (t : ℝ) (ht : t ∈ Icc 0 T) : y t ∈ valid S :=
    hv ⟨t,ht,Metric.mem_closedBall_self hr.le⟩
  have tr : Trial S T y d ε :=
    ⟨hcont,hd,fun t ht => projected_defect he res (good t (Ico_subset_Icc_self ht)) (hc t ht)⟩
  obtain ⟨x,hx,hb'⟩ := certified hT hr hb hv hl tr (fun t ht _ hw => ⟨t,ht,hw⟩) hi hε hR
  exact ⟨x,hx,fun t ht => ⟨hb' t ht,fun h =>
    match_fronts h (hx.2 t ht).1 (good t ht) (hb' t ht)⟩⟩

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.resolution_of_missing
#print axioms Kasumi.FreeBoundary.Medium.Tail.test_tail
#print axioms Kasumi.FreeBoundary.Medium.Tail.projected_defect
#print axioms Kasumi.FreeBoundary.Medium.Tail.spatial_bound
