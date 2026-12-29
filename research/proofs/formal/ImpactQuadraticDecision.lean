import ImpactQuadraticExist

/-! A finite test for consistency as well as sharp prediction under two extra scalar inequalities. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


variable {p q : ℝ}

theorem energy_present (ht : 0 < t) (hz : Curvature t Z)
    [Fintype ι] (h : (u,r) ∈ enumerate Z) : Feasible Z u r := by
  classical
  obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨v,hv,hq⟩ := Finset.mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
  exact (test_correct ht.le hz (Finset.mem_filter.mp hv).2).1

theorem decide_sensor [Fintype ι] [Nonempty ι] (ht : 0 < t) :
    (∃ u, Strict (sensor t τ σ p q A) u) ↔
      ∃ L H r s, L < H ∧ (L,r) ∈ enumerate (sensor t τ σ p q A) ∧
        (H,s) ∈ enumerate (sensor t τ σ p q A) := by
  have hz := sensor_curvature t τ σ p q A
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨L,H,h⟩ := sensor_solved ht hu
    obtain ⟨r,s,_,_,he⟩ := enumerate_exact ht hz h
    exact ⟨L,H,r,s,h.lt,by rw [he]; simp,by rw [he]; simp⟩
  rintro ⟨L,H,r,s,hl,hx,hy⟩
  obtain ⟨u,hu⟩ := exists_between hl
  exact ⟨u,strict_between ht (energy_present ht hz hx) (energy_present ht hz hy) hu⟩

theorem sensor_over {K : Subfield ℝ} (ht : t ∈ K) (hτ : τ ∈ K) (hσ : σ ∈ K)
    (hp : p ∈ K) (hq : q ∈ K) (ha : ∀ i, readOver K (A i)) (i : Side ι) :
    rowOver K (sensor t τ σ p q A i) := by
  rcases i with ⟨i,b⟩|b
  · exact rows_over ht hτ hσ ha (.inl (i,b))
  cases b <;> simp [sensor,threshold,rowOver,K.neg_mem hp,K.neg_mem hq,K.zero_mem,K.one_mem]

theorem screened_search [Fintype ι] [Nonempty ι] {K : Subfield ℝ}
    (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : FitsTable t A)
    (hn : pair τ σ ∉ range (site ∘ A)) (ht' : t ∈ K) (hτ : τ ∈ K) (hσ : σ ∈ K)
    (hp' : p ∈ K) (hq' : q ∈ K) (h : ∀ i, readOver K (A i))
    (hv : Strict (sensor t τ σ p q A) v) :
    ∃ L H r s, L < H ∧ enumerate (sensor t τ σ p q A) = {(L,r),(H,s)} ∧
      OneRoot K L r ∧ OneRoot K H s ∧
      {u | ∃ F, screened t (pair τ σ) p q F ∧ Reads A F ∧ F (pair τ σ) = u} = Ioo L H := by
  have hz := sensor_curvature t τ σ p q A
  obtain ⟨L,H,hc⟩ := sensor_solved ht hv
  obtain ⟨r,s,hr,hs,he⟩ := enumerate_exact ht hz hc
  have hk := sensor_over ht' hτ hσ hp' hq' h
  exact ⟨L,H,r,s,hc.lt,he,endpoint_over ht hz hv hk hr,endpoint_over ht hz hv hk hs,
    Set.ext fun u => (sensor_iff ht hp hq ha hn).trans (hc.interior u)⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.energy_present
#print axioms Kasumi.Impact.Envelope.Quadratic.decide_sensor
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_over
#print axioms Kasumi.Impact.Envelope.Quadratic.screened_search
