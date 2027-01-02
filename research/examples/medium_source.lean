import medium_dual
import medium_mach
import medium_certificate

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H]

def net (S : System H) (y : State H) :=
  applied S y.2.1 y.2.2 - stress S.L S.b y.1

/-- A locally Lipschitz preimage for the total load on admissible states.
The value away from the admissible set plays no role. -/
structure Lift (S : System H) where
  visible : Visible S.L S.b
  accel : State H → H
  source : ∀ y ∈ valid S, gram S.L S.b (accel y) = net S y
  regular : ∀ y ∈ valid S, NearLip accel y

variable {S : System H}

/-- The load and its local increments can both be tested before solving
the equation. No lower bound on the physical mass is required. -/
theorem lift_iff (hv : Visible S.L S.b) :
    Nonempty (Lift S) ↔ ∀ p ∈ valid S,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ w, |⟪net S p,w⟫| ≤ C * ‖gram S.L S.b w‖) ∧
      ∃ K : ℝ≥0, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, ∀ w,
        |⟪net S x - net S y,w⟫| ≤ K * dist x y * ‖gram S.L S.b w‖ := by
  constructor
  · rintro ⟨A⟩ p hp
    obtain ⟨K,V,hV,hl⟩ := A.regular p hp
    refine ⟨⟨_,norm_nonneg (A.accel p),(dominated_load _ _ hv _ (norm_nonneg _)).mpr
      ⟨_,A.source p hp,le_rfl⟩⟩,K,V ∩ valid S,inter_mem hV ((open_valid S).mem_nhds hp),?_⟩
    intro x hx y hy
    apply (dominated_load _ _ hv _ (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
    exact ⟨A.accel x - A.accel y,by rw [map_sub,A.source _ hx.2,A.source _ hy.2],
      by rw [← dist_eq_norm]; exact hl.dist_le_mul x hx.1 y hy.1⟩
  · intro h
    have existsFun (y : State H) : ∃ a, y ∈ valid S → gram S.L S.b a = net S y := by
      by_cases hy : y ∈ valid S
      · obtain ⟨C,hC,hc⟩ := (h y hy).1
        obtain ⟨a,ha,_⟩ := (dominated_load _ _ hv _ hC).mp hc
        exact ⟨a,fun _ => ha⟩
      · exact ⟨0,fun he => (hy he).elim⟩
    choose f hf using existsFun
    refine ⟨⟨hv,f,hf,fun p hp => ?_⟩⟩
    obtain ⟨K,U,hU,hl⟩ := (h p hp).2
    refine ⟨K,U ∩ valid S,inter_mem hU ((open_valid S).mem_nhds hp),
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    obtain ⟨a,ha,hb⟩ := (dominated_load _ _ hv _ (mul_nonneg K.coe_nonneg dist_nonneg)).mp
      (hl x hx.1 y hy.1)
    rw [dist_eq_norm,show f x - f y = a by
      apply gram_inj _ _ hv
      rw [ha,map_sub,hf _ hx.2,hf _ hy.2]]
    exact hb

variable (A : Lift S)

def drift (y : State H) : State H := (y.2.1,A.accel y,changes S y.2.1 y.2.2)

theorem drift_lip (y : State H) (hy : y ∈ valid S) : NearLip (drift A) y :=
  (smooth_lip (f:=fun z : State H => z.2.1) (contDiff_fst.comp contDiff_snd).contDiffAt).pair
    ((A.regular y hy).pair (changes_lip S y))

theorem source_test (y : State H) (hy : y ∈ valid S) (a : H) :
    (∀ w, ordinary S.L S.b a w + work S.L S.b y.1 w = ⟪applied S y.2.1 y.2.2,w⟫) ↔
      a = A.accel y := by
  constructor
  · intro h
    apply gram_inj _ _ A.visible
    rw [A.source _ hy]
    apply ext_inner_right ℝ
    intro w
    rw [gram_inner,net,inner_sub_left,stress_work S.L S.b hy]
    exact eq_sub_of_add_eq (h w)
  · rintro rfl w
    rw [← gram_inner,A.source _ hy,net,inner_sub_left,stress_work S.L S.b hy,sub_add_cancel]

variable {q v : H} {T : ℝ} {x y : ℝ → State H}

theorem ordinary_path_iff :
    OrdinaryMotion S q v T x ↔ Path (drift A) (valid S) (start q v) T x := by
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi, fun s hs => ?_⟩
    obtain ⟨hg,hq,⟨a,hv,ha⟩,hz⟩ := h s hs
    exact ⟨hg,hq.prodMk ((hv.congr_deriv ((source_test A (x s) hg a).mp ha)).prodMk hz)⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi, fun s hs => ?_⟩
    obtain ⟨hg,hd⟩ := h s hs
    exact ⟨hg,first_rate hd,⟨_,first_rate (second_rate hd),
      (source_test A (x s) hg _).mpr rfl⟩,second_rate (second_rate hd)⟩

include A

theorem ordinary_local (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ T > (0:ℝ), ∃ x, OrdinaryMotion S q v T x := by
  obtain ⟨t,ht,x,hx⟩ := local_path (x₀:=start q v) (open_valid S) (drift_lip A) hq
  exact ⟨t,ht,x,(ordinary_path_iff A).mpr hx⟩

theorem ordinary_unique (hx : OrdinaryMotion S q v T x) (hy : OrdinaryMotion S q v T y) :
    EqOn x y (Icc 0 T) :=
  path_unique (drift_lip A) ((ordinary_path_iff A).mp hx) ((ordinary_path_iff A).mp hy)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.lift_iff
#print axioms Kasumi.FreeBoundary.Medium.drift_lip
#print axioms Kasumi.FreeBoundary.Medium.source_test
#print axioms Kasumi.FreeBoundary.Medium.ordinary_path_iff
#print axioms Kasumi.FreeBoundary.Medium.ordinary_local
#print axioms Kasumi.FreeBoundary.Medium.ordinary_unique
