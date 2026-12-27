import SimplexResidual
import SimplexRoute
import SimplexBudget

/-! A velocity tolerance for approximate cell coefficients, arbitrary
written face changes, and a pressure iterate. Every input to the bound
is independent of the unknown exact graph and cell coefficients. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {a m k : ℕ}

variable {G : Grid C I} {V : Volume I a} {R : Rule I m} {s : Solution C I}

theorem signed_from_solution (hg : Valid G) (hs : Solved G V R s) :
    Signed G.mate (rawRates G R) := by
  have h := signed_add hs.feasible.1 (correction_signed hg.graph s.1)
  rwa [graphRates,projected,sub_add_cancel] at h

def faceBudget (G : Grid C I) (R : Rule I m) (q : C → ℝ)
    (t : Occurrence C I → ℝ) (i : C) (δ b : Side I → ℝ) (f : Side I) :=
  (|2*(δ f + rawRates G R (i,f)) - t (i,f) - graphRates G R q (i,f)| + b f) / 2

def EdgeCertificate (G : Grid C I) (R : Rule I m) (q : C → ℝ)
    (t : Occurrence C I → ℝ) (i : C) (b : Side I → ℝ) :=
  ∀ f, 0 ≤ b f ∧ G.mobility (i,f) * effort G.mate G.mobility (t - graphRates G R q) ≤ b f ^ 2

variable {t : Occurrence C I → ℝ} {i : C} {b : Side I → ℝ} {q : C → ℝ}

theorem issued_bound (hg : Valid G) (hs : Solved G V R s)
    (ht : Feasible G.mate G.mobility (rawRates G R) t) (hb : EdgeCertificate G R q t i b)
    (δ : Side I → ℝ) (f : Side I) :
    |changes G R (graphRates G R s.1) i f - δ f| ≤ faceBudget G R q t i δ b f := by
  have h := sphere_radius hg.graph (signed_from_solution hg hs) hs.feasible.2.1 ht q (i,f)
    (hb f).1 (hb f).2 (δ f + rawRates G R (i,f))
  change |graphRates G R s.1 (i,f) - rawRates G R (i,f) - δ f| ≤ _
  rw [show graphRates G R s.1 (i,f) - rawRates G R (i,f) - δ f =
    - (δ f + rawRates G R (i,f) - graphRates G R s.1 (i,f)) by ring,abs_neg]
  exact h

theorem speed_certificate [Nonempty I] (hg : Valid G) (hs : Solved G V R s)
    (ht : Feasible G.mate G.mobility (rawRates G R) t) (hb : EdgeCertificate G R q t i b)
    (δ : Side I → ℝ) {c ε : Coeff I}
    (hc : ∀ a, |sampleError (weighted (G.metric i) (G.velocity i)) c a| ≤ ε a)
    {l B : ℝ} (hl : 0 < l) (hz : ∀ y, Inside y → l ≤ G.volume i y)
    {j : I} (hj : ∀ f, rowSize (G.shape i) j (knot f) ≤ B) :
    ∀ y, Inside y →
      |physicalFlow G R (graphRates G R s.1) s.2 i j y -
        transport (G.shape i) (G.volume i) (G.velocity i) δ c j y| ≤
        speedBudget l B (faceBudget G R q t i δ b) ε :=
  velocity_uniform Fintype.card_ne_zero (hg.geometry i).shape hl hj hz (hs.cells i).1
    (issued_bound hg hs ht hb δ) hc _

theorem repaired_witness (hg : Valid G) (hs : Solved G V R s) (q : C → ℝ) :
    ∃ v : C → Occurrence C I → ℝ, (∀ i, Route G.mate G.mobility i (v i)) ∧
      Feasible G.mate G.mobility (rawRates G R) (repair (graphRates G R q) v) := by
  choose v hv using route_exists hg.graph
  exact ⟨v,hv,repaired_pressure hg.graph (signed_from_solution hg hs) q hv⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.signed_from_solution
#print axioms Kasumi.Simplex.issued_bound
#print axioms Kasumi.Simplex.speed_certificate
#print axioms Kasumi.Simplex.repaired_witness
