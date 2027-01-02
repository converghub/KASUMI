import medium_gc_global
import medium_gc_box
import medium_certificate
import medium_gc_exterior

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Metric
open scoped RealInnerProductSpace NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S : System H} {q v : H} {C B T R ε δ r M : ℝ} {K : ℝ≥0} {y d : ℝ → State H}

def trialTube (y : ℝ → State H) (T R : ℝ) : Set (State H) :=
  {z | ∃ t ∈ Icc 0 T, z ∈ closedBall (y t) R}

/-- Bounds may be shared by all labels and times in a cell. The interval
must absorb the state error before its corner determinants are tested. -/
def CornerTest (S : System H) (y : ℝ → State H) (T C R : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ p ∈ S.b.region, ∃ lo hi : Mat, ∃ m > (0 : ℝ),
    (∀ i j, lo i j ≤ matrix S.L (y t).1 p i j - C*R ∧
      matrix S.L (y t).1 p i j + C*R ≤ hi i j) ∧
    ∀ A, Corner A lo hi → m ≤ jac A

theorem valid_tube (hb : Bound S.L S.b.region C) (htest : CornerTest S y T C R) :
    trialTube y T R ⊆ valid S := by
  rintro z ⟨t,ht,hz⟩ p hp
  obtain ⟨lo,hi,m,hm,he,hc⟩ := htest t ht p hp
  have hd := mem_closedBall.mp hz
  rw [Prod.dist_eq,max_le_iff] at hd
  have hg := (hb.grad z.1 (y t).1 hp).trans (mul_le_mul_of_nonneg_left hd.1 hb.1.le)
  refine hm.trans_le (box_lower (A := matrix S.L z.1 p) ?_ hc)
  intro i j
  have hj : |matrix S.L z.1 p i j - matrix S.L (y t).1 p i j| ≤ C*R := by
    simp only [matrix,Pi.add_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    let D := grad S.L z.1 p - grad S.L (y t).1 p
    exact (norm_le_pi_norm (D i) j).trans ((norm_le_pi_norm D i).trans hg)
  exact ⟨(he i j).1.trans (by linarith only [(abs_le.mp hj).1]),
    le_trans (by linarith only [(abs_le.mp hj).2]) (he i j).2⟩

/-- One ambient correspondence works for every interface at once.
The distance bound applies on their material labels inside the body. -/
def FrontMatch (S : System H) (x z : State H) (D : ℝ) : Prop :=
  ∃ e : Vec ≃ₜ Vec, ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
    (∀ p, e (place S.L x.1 p) = place S.L z.1 p) ∧
    (∀ p ∈ place S.L x.1 '' S.b.region, ‖p - e p‖ ≤ D) ∧
    ∀ A F : Set Vec, BijOn e
      (frontier (place S.L x.1 '' A) ∩ frontier (place S.L x.1 '' F))
      (frontier (place S.L z.1 '' A) ∩ frontier (place S.L z.1 '' F))

theorem match_fronts (h : InvertibleOnGood S.L S.b) {x z : State H}
    (hx : x ∈ valid S) (hz : z ∈ valid S) (he : Enclosed S x z C B) :
    FrontMatch S x z (C*B) := by
  let a := good_homeomorph h (q := x.1) hx
  let b := good_homeomorph h (q := z.1) hz
  let e := a.symm.trans b
  have hp (p : Vec) : e (place S.L x.1 p) = place S.L z.1 p :=
    congrArg b (a.symm_apply_apply p)
  refine ⟨e,(place_smooth S.L z.1).comp (good_inverse_smooth h (q := x.1) hx),
    (place_smooth S.L x.1).comp (good_inverse_smooth h (q := z.1) hz),hp,?_,?_⟩
  · rintro _ ⟨p,hp',rfl⟩
    rw [hp]
    exact (he.2.2 p hp').1
  · intro A F
    rw [good_interface h (q := x.1) hx,good_interface h (q := z.1) hz]
    refine ⟨?_,e.injective.injOn,?_⟩
    · rintro _ ⟨p,hm,rfl⟩
      exact ⟨p,hm,(hp p).symm⟩
    · rintro _ ⟨p,hm,rfl⟩
      exact ⟨_,mem_image_of_mem _ hm,hp p⟩

variable [CompleteSpace H]

/-- The two trial bounds can be checked by virtual work. The first
measures the residual with the additional stress present. The second
bounds the acceleration due to that stress alone, before weighting. -/
theorem bulk_residual {z a : State H} (hz : z ∈ valid S)
    (hp : dist a.1 z.2.1 ≤ ε)
    (hc : dist a.2.2 (changes S z.2.1 z.2.2) ≤ ε)
    (hM : 0 ≤ M)
    (hw : ∀ w : H,
      let g := ∫ X, guardSlope (vol S.L z.1 X) *
        contract (Impact.Solid.cofactor (matrix S.L z.1 X)) (spatial (displ S.L w) X) ∂S.b.vol
      |bilinear S.inertia a.2.1 w + work S.L S.b z.1 w + r*g -
        ⟪applied S z.2.1 z.2.2,w⟫| ≤ S.inertia.c * ε * ‖w‖ ∧
      |g| ≤ S.inertia.c * M * ‖w‖) :
    dist a (flow (bulk S) r z) ≤ ε ∧ ‖perturb (bulk S) z‖ ≤ M := by
  let u := solveMass S.inertia (guardForce S.L S.b z.1)
  have hu (w : H) : bilinear S.inertia u w = ∫ X, guardSlope (vol S.L z.1 X) *
      contract (Impact.Solid.cofactor (matrix S.L z.1 X)) (spatial (displ S.L w) X) ∂S.b.vol :=
    (solve_work S.inertia _ w).trans (guard_work S.L S.b (q := z.1) hz w)
  constructor
  · have hd : Defect S z (a + r • perturb (bulk S) z) ε := by
      refine ⟨hz,?_,fun w => ?_,?_⟩
      · simpa [perturb] using hp
      · change |bilinear S.inertia (a.2.1 + r • u) w + _ - _| ≤ _
        rw [← op_apply,map_add,map_smul,ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply,smul_eq_mul,op_apply,op_apply,hu,
          add_right_comm (bilinear S.inertia a.2.1 w)]
        exact (hw w).1
      · simpa [perturb] using hc
    have hb := defect_bound S hd
    rw [dist_eq_norm,flow,sub_sub_eq_add_sub]
    rwa [dist_eq_norm] at hb
  · change ‖((0,u,0) : State H)‖ ≤ M
    rw [Prod.norm_def,Prod.norm_def,norm_zero,norm_zero,max_le_iff,max_le_iff]
    refine ⟨hM,?_,hM⟩
    by_cases h : u = 0
    · rwa [h,norm_zero]
    apply le_of_mul_le_mul_left _ S.inertia.pos
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    rw [mul_assoc,← pow_two]
    exact (positive_form S.inertia u).trans ((hu u).le.trans
      ((le_abs_self _).trans (hw u).2))

theorem trial_transfer {P : Potential S} (hr : 0 ≤ r)
    (hy : EvolveMotion.Approx (fun _ => flow P r) 0 T y d ε)
    (hm : ∀ t ∈ Ico 0 T, ‖perturb P (y t)‖ ≤ M) :
    EvolveMotion.Approx (fun _ => field S) 0 T y d (ε+r*M) := by
  refine ⟨hy.cont,hy.deriv,fun t ht => ?_⟩
  refine (dist_triangle (d t) (flow P r (y t)) (field S (y t))).trans
    (add_le_add (hy.residual t ht) ?_)
  rw [dist_comm,dist_eq_norm,flow,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hm t ht) hr

theorem certified_box {P : Potential S} (hT : 0 ≤ T) (hr : 0 ≤ r) (hR : 0 < R)
    (hb : Bound S.L S.b.region C) (htest : CornerTest S y T C R)
    (hl : LipschitzOnWith K (field S) (trialTube y T R))
    (hy : EvolveMotion.Approx (fun _ => flow P r) 0 T y d ε)
    (hm : ∀ t ∈ Ico 0 T, ‖perturb P (y t)‖ ≤ M)
    (hi : dist (start q v) (y 0) ≤ δ) (hε : 0 ≤ ε+r*M)
    (hfit : gronwallBound δ K (ε+r*M) T ≤ R) :
    ∃ x, Weak S q v T x ∧ ∀ t ∈ Icc 0 T,
      Enclosed S (x t) (y t) C (gronwallBound δ K (ε+r*M) t) ∧
      (InvertibleOnGood S.L S.b → FrontMatch S (x t) (y t) (C*gronwallBound δ K (ε+r*M) t)) := by
  have hs : ∀ t ∈ Icc 0 T, closedBall (y t) R ⊆ trialTube y T R :=
    fun t ht _ hz => ⟨t,ht,hz⟩
  have hu := valid_tube hb htest
  obtain ⟨x,⟨hx,hd⟩,he⟩ := tube_path hT hR hl (trial_transfer hr hy hm) hs hi
    (tube_bound (dist_nonneg.trans hi) hε hfit)
  refine ⟨x,weak_iff.mpr ⟨hx,fun s h => ⟨hu (hd s h).1,(hd s h).2⟩⟩,fun t ht => ?_⟩
  have hall := all_labels hb (he t ht)
  exact ⟨hall,fun h => match_fronts h (hu (hd t ht).1)
    (hu (hs t ht (mem_closedBall_self hR.le))) hall⟩

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.valid_tube
#print axioms Kasumi.FreeBoundary.Medium.Global.match_fronts
#print axioms Kasumi.FreeBoundary.Medium.Global.bulk_residual
#print axioms Kasumi.FreeBoundary.Medium.Global.trial_transfer
#print axioms Kasumi.FreeBoundary.Medium.Global.certified_box
