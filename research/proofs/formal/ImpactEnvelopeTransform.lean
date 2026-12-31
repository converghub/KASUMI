import ImpactEnvelopeTight

/-! Shift the first jet by the gradient to remove a strict upper curvature constraint. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f g : E → ℝ} {p q : E} {S : Set E} {t : ℝ}


def offset (t : ℝ) (p : E) (L : Dual E) := p + (-t) • vector L
def cost (t u : ℝ) (L : Dual E) := u + (-t)/2 * ‖vector L‖^2

theorem offset_gap {L M : Dual E} {u v : ℝ} :
    cost t u L + L (offset t q M - offset t p L) < cost t v M ↔
    u + L (q-p) + t/2 * ‖M - L‖^2 < v := by
  have he : offset t q M - offset t p L = q-p-t • vector (M-L) := by
    simp only [offset,neg_smul,vector_sub,smul_sub]
    abel
  rw [he,cost,cost,map_sub,map_smul,smul_eq_mul,←norm_vector (M-L),vector_sub,
    norm_sub_sq_real,inner_vector]
  simp only [map_sub,vector_self,norm_vector]
  constructor <;> intro h <;> linarith

theorem restore_jet (ht : 0 < t) (hg : Good K g) {u : ℝ} {L : Dual E}
    (hv : g (offset t p L) = cost t u L) (hd : fderiv ℝ g (offset t p L) = L) :
    proxEnvelope t g p = u ∧ fderiv ℝ (proxEnvelope t g) p = L := by
  have hx : proxShift t g (offset t p L) = p := by
    rw [proxShift,proxGrad,hd,offset,neg_smul]
    abel
  have a := prox_envelope_eq ht hg (offset t p L)
  have b := (prox_envelope_deriv ht hg (offset t p L)).2
  rw [proxLift,hv,hx,proxGrad,hd,cost] at a
  rw [hx,hd] at b
  exact ⟨by linarith,b⟩

theorem finite_capped {ι : Type*} [Finite ι] [Nonempty ι]
    (x : ι → E) (c : ι → ℝ) (L : ι → Dual E)
    (ho : IsOpen K) (hk : Convex ℝ K) (ht : 0 < t)
    (hL : ∀ i, L i ∈ K) (h : ∀ i j, i ≠ j →
      c i + L i (x j-x i) + t/2 * ‖L j-L i‖^2 < c j) :
    ∃ f, (∀ y, TightAt t K f y) ∧ ∀ i, f (x i) = c i ∧ fderiv ℝ f (x i) = L i := by
  let z := fun i => offset t (x i) (L i)
  choose g hg he hd using fun i => jet ho (z i) (cost t (c i) (L i)) (hL i)
  have H : Separated z g := by
    intro i j hij
    rw [tangent,he,he,hd]
    exact offset_gap.mpr (h i j hij)
  obtain ⟨G,hG,hm⟩ :=
    interpolate ho hk (fun i => Eventually.of_forall (hg i)) H
  exact ⟨_,prox_envelope_tight ht hG,fun i => restore_jet ht hG
    ((hm i).eq_of_nhds.trans (he i)) ((hm i).fderiv_eq.trans (hd i))⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.offset_gap
#print axioms Kasumi.Impact.Envelope.restore_jet
#print axioms Kasumi.Impact.Envelope.finite_capped
