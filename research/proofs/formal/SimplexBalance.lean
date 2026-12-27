import SimplexRT

/-! The admissible face inputs need not equal the exact moments. A distinct
term records their signed discrepancy. The sampled residual bound is sharp
for fixed face increments and arbitrary real coefficient vectors. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {v : Field I}

def increment (target raw : Side I → ℝ) := fun f => target f - raw f

def incompatibility (R : Rule I (n+1)) (v : Field I) (target raw : Side I → ℝ) :=
  fact (Fintype.card I) * (incidence target + (incidence (rate R v) - incidence raw))

theorem issued_rate (R : Rule I (n+1)) (v : Field I) (target raw : Side I → ℝ)
    (c : Index I n → ℝ) (f : Side I) :
    rate R (updated v (increment target raw) c) f = target f + (rate R v f - raw f) := by
  rw [rate_updated,increment]
  ring

theorem balance [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1)) (hv : ∀ i, Poly (n+1) (v i))
    (target raw : Side I → ℝ) (c : Index I n → ℝ) (x : Pt I) :
    divergence (updated v (increment target raw) c) x =
      incompatibility R v target raw + response (sampleError (divergence v) c) x := by
  rw [updated_divergence hn R hv,
    show rate R (updated v (increment target raw) c) =
      fun f => target f + (rate R v f - raw f) from funext (issued_rate _ _ _ _ _),
    incidence_add,incidence_sub]
  rfl

theorem balance_bound [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1))
    (hv : ∀ i, Poly (n+1) (v i)) (target raw : Side I → ℝ) (c : Index I n → ℝ)
    {ε : Index I n → ℝ} (hr : ∀ a, |sampleError (divergence v) c a| ≤ ε a) (x : Pt I) :
    |divergence (updated v (increment target raw) c) x| ≤
      |incompatibility R v target raw| + radius ε x := by
  rw [balance hn R hv]
  exact (abs_add_le _ _).trans (add_le_add_left (response_bound hr x) _)

theorem balance_attained [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1))
    (hv : ∀ i, Poly (n+1) (v i)) (target raw : Side I → ℝ)
    {ε : Index I n → ℝ} (he : ∀ a, 0 ≤ ε a) (x : Pt I) :
    ∃ c : Index I n → ℝ, (∀ a, |sampleError (divergence v) c a| = ε a) ∧
      |divergence (updated v (increment target raw) c) x| =
        |incompatibility R v target raw| + radius ε x := by
  have hd : Poly n (divergence v) := poly_divergence hv
  obtain ⟨c,h,hc⟩ := shifted_attained hn hd he x
    (fact (Fintype.card I) * incidence (increment target raw))
  refine ⟨c,h,?_⟩
  rw [apply_rows hv,hc,flux_green R hv,incompatibility]
  unfold increment
  rw [incidence_sub]
  ring_nf

theorem balanced [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1)) (hv : ∀ i, Poly (n+1) (v i))
    (target : Side I → ℝ) (ht : incidence target = 0) (c : Index I n → ℝ)
    (he : ∀ a, assembled c a = divergence v (node a)) :
    let z := updated v (increment target (rate R v)) c
    rate R z = target ∧ divergence z = fun _ => 0 := by
  constructor
  · funext f; simp only [issued_rate,sub_self,add_zero]
  · funext x; rw [balance hn R hv]
    simp [incompatibility,ht,response,sampleError,he]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.issued_rate
#print axioms Kasumi.Simplex.balance
#print axioms Kasumi.Simplex.balance_bound
#print axioms Kasumi.Simplex.balance_attained
#print axioms Kasumi.Simplex.balanced
