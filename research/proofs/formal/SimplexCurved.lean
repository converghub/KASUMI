import SimplexTransport

/-! A local proof that connects sampled residuals, the issued graph
rates, and the divergence of the physical transport field, including
a sharp a posteriori estimate for nonzero fixed-input residuals. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable [Nonempty I] {F u U : Field I} {A : Tensor I} {Z : Scalar I} {x : Pt I}

abbrev Coeff (I : Type) [Fintype I] := Index I (Fintype.card I) → ℝ
abbrev Faces (I : Type) [Fintype I] := Rule I (Fintype.card I + 1)

theorem curved_identity (g : Geometry F A Z) (hz : Z x ≠ 0) (hu : ∀ a, Poly 2 (u a))
    (R : Faces I) (target raw : Side I → ℝ) (c : Coeff I) :
    let w := transport F Z u (increment target raw) c
    Z x * geomDiv A Z w x =
      incompatibility R (applyMatrix A u) target raw + response (sampleError (weighted A u) c) x := by
  dsimp only
  rw [weighted_div hz,transport_piola g hz hu,
    balance Fintype.card_ne_zero R (poly_pull g hu),poly_piola g hu]

theorem curved_bound (g : Geometry F A Z) (hz : 0 < Z x) (hu : ∀ a, Poly 2 (u a))
    (R : Faces I) (target raw : Side I → ℝ) (c : Coeff I)
    {ε : Coeff I} (hr : ∀ a, |sampleError (weighted A u) c a| ≤ ε a) :
    let w := transport F Z u (increment target raw) c
    |geomDiv A Z w x| ≤
      (|incompatibility R (applyMatrix A u) target raw| + radius ε x) / Z x := by
  have h := balance_bound Fintype.card_ne_zero R (poly_pull g hu) target raw c
    (ε := ε) (by rw [poly_piola g hu]; exact hr) x
  dsimp only [geomDiv]
  rw [abs_div,transport_piola g hz.ne' hu,abs_of_pos hz]
  exact div_le_div_of_nonneg_right h hz.le

theorem curved_attained (g : Geometry F A Z) (hz : 0 < Z x) (hu : ∀ a, Poly 2 (u a))
    (R : Faces I) (target raw : Side I → ℝ) {ε : Coeff I} (he : ∀ a, 0 ≤ ε a) :
    ∃ c : Coeff I, (∀ a, |sampleError (weighted A u) c a| = ε a) ∧
      |geomDiv A Z (transport F Z u (increment target raw) c) x| =
        (|incompatibility R (applyMatrix A u) target raw| + radius ε x) / Z x := by
  obtain ⟨c,h,hc⟩ := balance_attained Fintype.card_ne_zero R (poly_pull g hu) target raw he x
  rw [poly_piola g hu] at h
  refine ⟨c,h,?_⟩
  rw [geomDiv,abs_div,transport_piola g hz.ne' hu,abs_of_pos hz,hc]

theorem physical_balance (g : Geometry F A Z) (hz : Z x ≠ 0) (hu : ∀ a, Poly 2 (u a))
    (R : Faces I) (target : Side I → ℝ) (c : Coeff I)
    (he : ∀ a, assembled c a = weighted A u (node a))
    (h : Represents F (transport F Z u (increment target (faceRate R A u)) c) U x) :
    Z x * divergence U (point F x) = fact (Fintype.card I) * incidence target := by
  rw [← physical_div g hz h,curved_identity g hz hu R target (faceRate R A u) c]
  simp [incompatibility,faceRate,response,sampleError,he]

theorem physical_zero_iff (g : Geometry F A Z) (hz : Z x ≠ 0) (hu : ∀ a, Poly 2 (u a))
    (R : Faces I) (target : Side I → ℝ) (c : Coeff I)
    (he : ∀ a, assembled c a = weighted A u (node a))
    (h : Represents F (transport F Z u (increment target (faceRate R A u)) c) U x) :
    divergence U (point F x) = 0 ↔ incidence target = 0 := by
  have eq := physical_balance g hz hu R target c he h
  rw [← mul_eq_zero_iff_left hz,eq,mul_eq_zero]
  simp [fact_nonzero]

theorem curved_solution (g : Geometry F A Z) (hz : ∀ y, Inside y → Z y ≠ 0)
    (hu : ∀ a, Poly 2 (u a)) (R : Faces I) (target : Side I → ℝ)
    (ht : incidence target = 0) :
    ∃! c : Coeff I,
      (∀ a, assembled c a = weighted A u (node a)) ∧
      let w := transport F Z u (increment target (faceRate R A u)) c
      faceRate R A w = target ∧
      ∀ y, Inside y → geomDiv A Z w y = 0 := by
  obtain ⟨c,hc,hunique⟩ := assembled_result Fintype.card_ne_zero
    (fun a : Index I (Fintype.card I) => weighted A u (node a))
  refine ⟨c,⟨congrFun hc,?_,?_⟩,fun _ h => hunique _ (funext h.1)⟩
  · funext f
    rw [transport_rate g hz]
    simp [increment]
  · intro y hy
    apply (mul_eq_zero_iff_left (hz y hy)).mp
    rw [curved_identity g (hz y hy) hu R target (faceRate R A u) c]
    simp [incompatibility,faceRate,response,sampleError,hc,ht]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.curved_identity
#print axioms Kasumi.Simplex.curved_bound
#print axioms Kasumi.Simplex.curved_attained
#print axioms Kasumi.Simplex.physical_balance
#print axioms Kasumi.Simplex.physical_zero_iff
#print axioms Kasumi.Simplex.curved_solution
