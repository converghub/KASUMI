import ImpactEnvelopeJet
import ImpactEnvelopePlane

/-! Stability in specific volume and entropy coordinates. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


def slope (P T : ℝ) : Dual Plane :=
  (-P) • EuclideanSpace.proj 0 + T • EuclideanSpace.proj 1

theorem slope_apply (P T : ℝ) (x : Plane) :
    slope P T x = -P*x 0 + T*x 1 := rfl

theorem split_pair (x : Plane) : x = x 0 • pair 1 0 + x 1 • pair 0 1 := by
  ext i
  fin_cases i <;> simp [pair]

theorem slope_mem (P T : ℝ) : slope P T ∈ cone ↔ 0 < P ∧ 0 < T := by
  simp [cone,slope_apply,fst,snd]

theorem slope_full (L : Dual Plane) : L = slope (-(L (pair 1 0))) (L (pair 0 1)) := by
  ext x
  rw [slope_apply]
  conv_lhs => rw [split_pair x]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem cone_ex {L : Dual Plane} (h : L ∈ cone) :
    ∃ P T, 0 < P ∧ 0 < T ∧ L = slope P T :=
  ⟨_,_,neg_pos.mpr h.1,h.2,slope_full L⟩

def evaluate (v : Plane) : Dual Plane →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v

theorem cone_open : IsOpen cone :=
  (isOpen_lt (evaluate (pair 1 0)).continuous continuous_const (g := fun _ => (0:ℝ))).inter
    (isOpen_lt continuous_const (evaluate (pair 0 1)).continuous (f := fun _ => (0:ℝ)))

theorem cone_convex : Convex ℝ cone :=
  (convex_halfSpace_lt (evaluate (pair 1 0)).isLinear 0).inter
    (convex_halfSpace_gt (evaluate (pair 0 1)).isLinear 0)

theorem positive_open : IsOpen positive :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
    (f := fun _ => (0 : ℝ))

theorem positive_convex : Convex ℝ positive :=
  convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).isLinear 0

def pval (F : Plane → ℝ) (x : Plane) := -(fderiv ℝ F x (pair 1 0))
def tval (F : Plane → ℝ) (x : Plane) := fderiv ℝ F x (pair 0 1)

theorem tangent_plane (F : Plane → ℝ) (x y : Plane) :
    tangent F x y = F x - pval F x * (y 0-x 0) + tval F x * (y 1-x 1) := by
  have h : fderiv ℝ F x = slope (pval F x) (tval F x) := slope_full _
  rw [tangent, h, slope_apply, PiLp.sub_apply, PiLp.sub_apply]
  ring

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.slope_apply
#print axioms Kasumi.Impact.Envelope.split_pair
#print axioms Kasumi.Impact.Envelope.slope_mem
#print axioms Kasumi.Impact.Envelope.slope_full
#print axioms Kasumi.Impact.Envelope.cone_ex
#print axioms Kasumi.Impact.Envelope.cone_open
#print axioms Kasumi.Impact.Envelope.cone_convex
#print axioms Kasumi.Impact.Envelope.positive_open
#print axioms Kasumi.Impact.Envelope.positive_convex
#print axioms Kasumi.Impact.Envelope.tangent_plane
