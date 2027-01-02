import medium_gc_continue
import medium_gc_critical
import medium_gc_limit

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At every label either the material occupies a positive fraction of
arbitrarily small balls or the kinematics exclude a zero determinant. -/
def Protected (L : Kernel H) (b : Body) : Prop :=
  ∀ p ∈ b.region, Thick b p ∨ ∀ q : H, 0 < vol L q p

theorem convex_protected (L : Kernel H) {b : Body} (hc : Convex ℝ b.region) :
    Protected L b := fun _ hp => .inl (thick_convex hc hp)

theorem good_limit {L : Kernel H} {b : Body} (h : Protected L b)
    {f : ℝ → H} {a : H} {t E : ℝ} (ht : Tendsto f (𝓝[<] t) (𝓝 a))
    (hg : ∀ᶠ r in 𝓝[<] t, f r ∈ Good L b.region)
    (he : ∀ᶠ r in 𝓝[<] t, guard L b (f r) ≤ E) :
    a ∈ Good L b.region := by
  intro x hx
  rcases h x hx with hp | hp
  · exact thick_positive ht hg he hp
  · exact hp a

variable [CompleteSpace H]

def bulk (S : System H) : Potential S where
  value := guard S.L S.b
  force := guardForce S.L S.b
  nonneg := guard_nonneg _ _
  locally := guard_lip _ _
  regular := guardForce_lip _ _
  rate := guard_rate _ _

variable {S : System H} {q v : H} {r T : ℝ} {x : ℝ → State H}

theorem guarded_path (h : Protected S.L S.b) (hr : 0 < r) (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ x, ∀ T : ℝ, 0 ≤ T → Motion (bulk S) r q v T x := by
  have hall (T : ℝ) (hT : 0 ≤ T) : ∃ x, Motion (bulk S) r q v T x :=
    extend_motion hr hq v hT (fun ht hg he => good_limit h ht hg he)
  simp_rw [motion_iff] at hall ⊢
  exact assemble_path (flow_lip (bulk S) r) hall

theorem guarded_work (hx : Motion (bulk S) r q v T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ a : H, HasDerivAt (fun s => (x s).2.1) a t ∧ ∀ w : H,
      bilinear S.inertia a w + work S.L S.b (x t).1 w +
      r * (∫ X, guardSlope (vol S.L (x t).1 X) *
        contract (Impact.Solid.cofactor (matrix S.L (x t).1 X))
          (spatial (displ S.L w) X) ∂S.b.vol) =
        ⟪applied S (x t).2.1 (x t).2.2,w⟫ := by
  obtain ⟨h,_,⟨a,hd,he⟩,_⟩ := hx.2 t ht
  exact ⟨a,hd,fun w => by rw [← guard_work S.L S.b h w]; exact he w⟩

theorem guarded_horizon (h : Protected S.L S.b) (hr : 0 < r) (hq : q ∈ Good S.L S.b.region)
    (v : H) (hT : 0 ≤ T) : ∃! z : Icc (0:ℝ) T → State H,
    ∃ x, Motion (bulk S) r q v T x ∧ z = fun t : Icc (0:ℝ) T => x (t : ℝ) := by
  obtain ⟨x,hx⟩ := guarded_path h hr hq v
  refine ⟨fun t => x t,⟨x,hx T hT,rfl⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  exact funext fun t => motion_unique hy (hx T hT) t.property

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.convex_protected
#print axioms Kasumi.FreeBoundary.Medium.Global.good_limit
#print axioms Kasumi.FreeBoundary.Medium.Global.guarded_path
#print axioms Kasumi.FreeBoundary.Medium.Global.guarded_work
#print axioms Kasumi.FreeBoundary.Medium.Global.guarded_horizon
