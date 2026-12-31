import ImpactQuadraticMix

/-! Certify both endpoints with no interior witness. The open interval fills itself. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


variable {p q : ℝ}

theorem signed_gap (ht : 0 < t) (hz : Curvature t Z)
    (h : Stationary Z u r w) (hs : Feasible Z v s) :
    0 ≤ mass Z w * (v-u) := by
  have hk := (mul_nonneg ht.le (abs_nonneg _)).trans (mass_bound ht.le hz h)
  exact (mul_nonneg (div_nonneg hk (by norm_num)) (norm_nonneg _)).trans (gap h hs)

theorem between [Finite ι] {w z : Weights (Side ι)} (ht : 0 < t) (hlt : L < H)
    (hl : Stationary (sensor t τ σ p q A) L r w)
    (hh : Stationary (sensor t τ σ p q A) H s z)
    (hl' : 0 < mass (sensor t τ σ p q A) w)
    (hh' : mass (sensor t τ σ p q A) z < 0) :
    Solved (sensor t τ σ p q A) L H := by
  have hz := sensor_curvature t τ σ p q A
  refine ⟨hlt,fun v => ⟨fun he => ?_,strict_between ht hl.feasible hh.feasible⟩,
    fun v => ⟨?_,?_⟩⟩
  · have h1 := direction ht.le hz hl he
    have h2 := direction ht.le hz hh he
    exact ⟨sub_pos.mp (pos_of_mul_pos_right h1 hl'.le),
      sub_neg.mp (neg_of_mul_pos_right h2 hh'.le)⟩
  · rintro ⟨a,ha⟩
    have h1 := signed_gap ht hz hl ha
    have h2 := signed_gap ht hz hh ha
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hl'),
      sub_nonpos.mp (nonpos_of_mul_nonneg_right h2 hh')⟩
  · intro hv
    rcases hv.1.eq_or_lt with rfl|h
    · exact ⟨_,hl.feasible⟩
    rcases hv.2.eq_or_lt with rfl|h'
    · exact ⟨_,hh.feasible⟩
    obtain ⟨a,ha⟩ := strict_between ht hl.feasible hh.feasible (u := v) ⟨h,h'⟩
    exact ⟨a,fun i => (ha i).le⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.signed_gap
#print axioms Kasumi.Impact.Envelope.Quadratic.between
