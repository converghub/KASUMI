import ImpactFiberRates

/-! A quantitative Legendre-Hadamard bound for arbitrary polarizations
and propagation directions. The estimate uses the full material metric
rate. The volume curvature pays for its axial component. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Finset PhaseAffine CrystalStability Filter Topology

theorem norm_sq_positive {a : Vec} (ha : a ≠ 0) : 0 < dot a a := by
  have h : ∃ i, a i ≠ 0 := by
    by_contra! he
    exact ha (funext he)
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,mem_univ _,by rw [←sq]; exact sq_pos_of_ne_zero hi⟩

theorem cross_square (F : Mat) (a b : Vec) :
    contract (crossRate F a b) (crossRate F a b) =
      2 * (dot (pulled F a) (pulled F a) * dot b b + (dot (pulled F a) b)^2) := by
  simp only [crossRate,contract,dot,Fin.sum_univ_three]
  ring

theorem pulled_lower {J G : ℝ} (hJ : 0 < J) (hu : J ≤ 1) (hg : |G| ≤ 1/2) (a : Vec) :
    J^2 * dot a a ≤ 2 * dot (pulled (tilt J G) a) (pulled (tilt J G) a) := by
  have h1 : 0 ≤ 1 - J^2 := by nlinarith only [hJ,hu]
  have h2 : 0 ≤ 1 - 2*G^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hg
    nlinarith only [hl,hr]
  simp [dot,pulled,tilt,Fin.sum_univ_three]
  linarith only [sq_nonneg (J*a 0),sq_nonneg (a 1 + 2*G*a 2),
    mul_nonneg h1 (add_nonneg (sq_nonneg (a 1)) (sq_nonneg (a 2))),
    mul_nonneg h2 (sq_nonneg (a 2))]

theorem metric_bound (D T : Mat) :
    contract D D ≤ 5 * contract (D-T) (D-T) + 5/4 * contract T T := by
  simp only [contract,Pi.sub_apply,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (4 * D i j - 5 * T i j)]

theorem target_bound {G : ℝ} (hg : |G| ≤ 1/2) (J L H : ℝ) :
    contract (targetRate J G L H) (targetRate J G L H) ≤ 4 * (J^2 * L^2 + H^2) := by
  have h : 0 ≤ 2 - 4*G^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hg
    nlinarith only [hl,hr]
  simp [contract,targetRate,Fin.sum_univ_three]
  linarith only [mul_nonneg h (sq_nonneg H)]

theorem metric_control {J G : ℝ} (hJ : 0 < J) (hu : J ≤ 1) (hg : |G| ≤ 1/2) (a b : Vec) :
    J^2 * (dot a a * dot b b) ≤
      5 * ((crossRate (tilt J G) a b 1 2)^2 + contract (tangent J G a b) (tangent J G a b)
        + J^2 * (jacRate (tilt J G) a b)^2) := by
  let F := tilt J G
  let D := crossRate F a b
  let L := jacRate F a b
  let T := targetRate J G L (D 1 2)
  have h : J^2 * (dot a a * dot b b) ≤ contract D D := by
    rw [show D = crossRate F a b from rfl,cross_square]
    have hb : 0 ≤ dot b b := sum_nonneg fun _ _ => mul_self_nonneg _
    unfold F
    linarith only [mul_le_mul_of_nonneg_right (pulled_lower hJ hu hg a) hb,
      sq_nonneg (dot (pulled (tilt J G) a) b)]
  refine h.trans ((metric_bound D T).trans ?_)
  change _ ≤ 5 * ((D 1 2)^2 + contract (D-T) (D-T) + J^2 * L^2)
  have ht : contract T T ≤ 4 * (J^2 * L^2 + (D 1 2)^2) := target_bound hg _ _ _
  linarith only [ht]

theorem transverse_bound (G : ℝ) (b : Vec) : -(|G| * dot b b) ≤ 2*G*b 1*b 2 := by
  have h : 0 ≤ |G| * (b 0)^2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  unfold dot
  rw [Fin.sum_univ_three]
  linarith only [h,mul_nonneg (sub_nonneg.mpr (le_abs_self G)) (sq_nonneg (b 1 - b 2)),
    mul_nonneg (by linarith only [neg_le_abs G] : 0 ≤ |G| + G) (sq_nonneg (b 1 + b 2))]

/-- A positive margin requires both sufficient volume stiffness and
sufficiently small shear. All quantities are in reference coordinates. -/
def margin (k K J G : ℝ) := min (k*J^2) K / 5 - k*|G|

theorem coercive {k K J G : ℝ} (hk : 0 < k) (hK : 0 < K) (hJ : 0 < J) (hu : J ≤ 1)
    (hg : |G| ≤ 1/2) (a b : Vec) :
    margin k K J G * (dot a a * dot b b) ≤
      fiberForm k J G a b + K * (jacRate (tilt J G) a b)^2 := by
  let c := min (k*J^2) K / J^2
  have hj := sq_pos_of_pos hJ
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : c ≤ k := (div_le_iff₀ hj).mpr (min_le_left _ _)
  have hid : c*J^2 = min (k*J^2) K := div_mul_cancel₀ _ hj.ne'
  have hc2 : c*J^2 ≤ K := hid.le.trans (min_le_right _ _)
  have ha : 0 ≤ dot a a := sum_nonneg fun _ _ => mul_self_nonneg _
  have hm := mul_le_mul_of_nonneg_left (metric_control hJ hu hg a b) hc
  have hs := mul_le_mul_of_nonneg_left (transverse_bound G b) (mul_nonneg hk.le ha)
  have h1 := mul_le_mul_of_nonneg_right hc1
    (add_nonneg (sq_nonneg (crossRate (tilt J G) a b 1 2)) (square_nonneg (tangent J G a b)))
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (jacRate (tilt J G) a b))
  rw [margin,←hid,fiberForm]
  linarith only [hs,hm,h1,h2]

theorem strongly_elliptic {U : ℝ → ℝ} {k K J G : ℝ}
    (hU : ∀ᶠ x in 𝓝 J, DifferentiableAt ℝ U x) (hK : HasDerivAt (deriv U) K J)
    (hk : 0 < k) (hJ : 0 < J) (hu : J ≤ 1) (hg : 5*|G| < J^2) (hv : 5*k*|G| < K)
    {a b : Vec} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < deriv (deriv (totalLine U k J G a b)) 0 := by
  have hpos : 0 < K := lt_of_le_of_lt (by positivity) hv
  have hsmall : |G| ≤ 1/2 := by nlinarith only [hg,hJ,hu]
  have hmargin : 0 < margin k K J G := by
    rw [margin,sub_pos,lt_div_iff₀ (by norm_num : (0:ℝ) < 5),lt_min_iff]
    constructor
    · linarith only [mul_lt_mul_of_pos_left hg hk]
    · linarith only [hv]
  rw [(total_second hU hK k G a b).deriv]
  exact (mul_pos hmargin (mul_pos (norm_sq_positive ha) (norm_sq_positive hb))).trans_le
    (coercive hk hpos hJ hu hsmall a b)

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.norm_sq_positive
#print axioms Kasumi.Impact.Atlas.Rail.cross_square
#print axioms Kasumi.Impact.Atlas.Rail.pulled_lower
#print axioms Kasumi.Impact.Atlas.Rail.metric_bound
#print axioms Kasumi.Impact.Atlas.Rail.target_bound
#print axioms Kasumi.Impact.Atlas.Rail.metric_control
#print axioms Kasumi.Impact.Atlas.Rail.transverse_bound
#print axioms Kasumi.Impact.Atlas.Rail.coercive
#print axioms Kasumi.Impact.Atlas.Rail.strongly_elliptic
