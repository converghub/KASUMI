import ImpactFiberRates

/-! A tunable objective material law. The weight is constant during a
variation. The complete first variation on every tilt is independent of
the weight, but the second variation gains the squared mismatch rate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled Finset PhaseAffine CrystalStability Filter Topology

def energy (w k : ℝ) (F : Mat) :=
  store k F + w*k/2 * contract (mismatch F) (mismatch F)

def piola (w k : ℝ) (F : Mat) : Mat := fun i j =>
  Rail.piola k F i j + w * (reinforcedPiola k F i j - Rail.piola k F i j)

theorem energy_affine (w k : ℝ) (F : Mat) :
    energy w k F = store k F + w * (reinforced k F - store k F) := by
  unfold energy reinforced
  ring

theorem original (k : ℝ) : energy 1 k = reinforced k ∧ piola 1 k = reinforcedPiola k := by
  constructor
  · funext F
    simp [energy_affine]
  funext F i j
  simp [piola]

theorem energy_tilt (w k J G : ℝ) : energy w k (tilt J G) = store k (tilt J G) := by
  simp [energy_affine,reinforced_tilt]

theorem piola_tilt (w k J G : ℝ) : piola w k (tilt J G) = Rail.piola k (tilt J G) := by
  funext i j
  simp [piola,reinforced_piola_tilt]

theorem objective (w k : ℝ) (Q F : Mat) (hQ : gram Q Q = eye) (hJ : jac Q = 1) :
    energy w k (stretch Q F) = energy w k F := by
  simp only [energy_affine,Rail.objective k Q F hQ,reinforced_objective k Q F hQ hJ]

theorem nonneg {w k : ℝ} (hw : 0 ≤ w) (hk : 0 ≤ k) (F : Mat) : 0 ≤ energy w k F :=
  add_nonneg (Rail.nonneg hk F) (mul_nonneg (by positivity) (square_nonneg _))

theorem potential (w k : ℝ) : Potential (energy w k) (piola w k) := by
  intro F t B hF
  have hs := Rail.potential k F t B hF
  have hr := reinforced_potential k F t B hF
  simp only [energy_affine]
  apply (hs.add ((hr.sub hs).const_mul w)).congr_deriv
  simp only [contract,piola,add_mul,sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_sum,mul_assoc]

/-- The unreinforced form includes the volume curvature K. -/
def bare (k K J G : ℝ) (a b : Vec) :=
  k * ((crossRate (tilt J G) a b 1 2)^2 + 2*G*(dot a a * b 1 * b 2)) +
    K * (jacRate (tilt J G) a b)^2

def penalty (k J G : ℝ) (a b : Vec) :=
  k * contract (tangent J G a b) (tangent J G a b)

def form (w k K J G : ℝ) (a b : Vec) := bare k K J G a b + w * penalty k J G a b

theorem energy_second (w k J G : ℝ) (a b : Vec) :
    HasDerivAt (deriv (fun t => energy w k (variation (tilt J G) a b t)))
      (form w k 0 J G a b) 0 := by
  let F := tilt J G
  have he : deriv (fun t => energy w k (variation F a b t)) =
      fun t => deriv (fun s => store k (variation F a b s)) t +
        w * (deriv (fun s => reinforced k (variation F a b s)) t -
          deriv (fun s => store k (variation F a b s)) t) := by
    funext t
    have hs := (line_deriv (Rail.potential k) F a b t).differentiableAt.hasDerivAt
    have hr := (line_deriv (reinforced_potential k) F a b t).differentiableAt.hasDerivAt
    simp only [energy_affine]
    exact (hs.add ((hr.sub hs).const_mul w)).deriv
  rw [he]
  have hs := fiber_second k F a b
  apply (hs.add (((reinforced_second k J G a b).sub hs).const_mul w)).congr_deriv
  unfold F form bare penalty fiberForm
  rw [tilt_gram]
  ring

theorem total_second {U : ℝ → ℝ} {J K : ℝ} (hU : ∀ᶠ x in 𝓝 J, DifferentiableAt ℝ U x)
    (hK : HasDerivAt (deriv U) K J) (w k G : ℝ) (a b : Vec) :
    HasDerivAt (deriv (fun t =>
      let F := variation (tilt J G) a b t
      energy w k F + U (jac F))) (form w k K J G a b) 0 := by
  let L := jacRate (tilt J G) a b
  have hj (t : ℝ) : HasDerivAt (fun s => J + s*L) L t := affine_rate _ _ _
  have h0 : J + 0*L = J := by ring
  have hu : HasDerivAt (fun t => deriv U (J + t*L) * L) (K * L^2) 0 := by
    have hd : HasDerivAt (deriv U) K (J + 0*L) := h0.symm ▸ hK
    apply ((hd.comp 0 (hj 0)).mul_const L).congr_deriv
    ring
  have he : form w k K J G a b = form w k 0 J G a b + K * L^2 := by
    unfold form bare L
    ring
  rw [he]
  apply ((energy_second w k J G a b).add hu).congr_of_eventuallyEq
  have ht : Tendsto (fun t => J + t*L) (𝓝 0) (𝓝 J) := by
    simpa only [ContinuousAt,h0] using (hj 0).continuousAt
  filter_upwards [ht.eventually hU] with t ht'
  simp only [affine_jacobian,tilt_jac]
  exact (((line_deriv (potential w k) (tilt J G) a b t).differentiableAt.hasDerivAt).add
    (ht'.hasDerivAt.comp t (hj t))).deriv

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.energy_affine
#print axioms Kasumi.Impact.Atlas.Rail.Armour.original
#print axioms Kasumi.Impact.Atlas.Rail.Armour.energy_tilt
#print axioms Kasumi.Impact.Atlas.Rail.Armour.piola_tilt
#print axioms Kasumi.Impact.Atlas.Rail.Armour.objective
#print axioms Kasumi.Impact.Atlas.Rail.Armour.nonneg
#print axioms Kasumi.Impact.Atlas.Rail.Armour.potential
#print axioms Kasumi.Impact.Atlas.Rail.Armour.energy_second
#print axioms Kasumi.Impact.Atlas.Rail.Armour.total_second
