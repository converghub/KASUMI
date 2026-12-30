import ImpactQuadraticDecision

/-! A basis stores at most three active inequalities. Repetitions are permitted. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


variable {κ : Type*} {μ : ℝ}

structure Basis (ι : Type*) where
  u : ℝ
  r : Quote
  w : Weights ι

def indices (b : Basis ι) := sample (b.w.i,b.w.j,b.w.k)
def active (Z : ι → Row) (b : Basis ι) := Z ∘ indices b

def localWeights (w : Weights ι) : Weights (Fin 3) := ⟨0,1,2,w.a,w.b,w.c⟩

def Optimal (Z : ι → Row) (μ : ℝ) (b : Basis ι) :=
  Stationary (active Z b) b.u b.r (localWeights b.w) ∧ 0 < μ * mass Z b.w

def reindex (g : ι → κ) (w : Weights ι) : Weights κ := ⟨g w.i,g w.j,g w.k,w.a,w.b,w.c⟩

theorem optimal_local {Y : κ → Row} {g : ι → κ}
    (h : Stationary (Y ∘ g) u r w) (hm : 0 < μ * mass (Y ∘ g) w) :
    Optimal Y μ ⟨u,r,reindex g w⟩ := by
  refine ⟨⟨?_,h.ha,h.hb,h.hc,h.ei,h.ej,h.ek,h.hx,h.hy⟩,hm⟩
  intro j
  fin_cases j
  · exact h.feasible w.i
  · exact h.feasible w.j
  · exact h.feasible w.k

variable {b : Basis ι}

theorem directed_row (h : Optimal Z μ b) : ∃ j, 0 < μ*(active Z b j).d := by
  by_contra! H
  have h₁ : μ*(Z b.w.i).d ≤ 0 := H 0
  have h₂ : μ*(Z b.w.j).d ≤ 0 := H 1
  have h₃ : μ*(Z b.w.k).d ≤ 0 := H 2
  have he := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h.1.ha.le h₁)
    (mul_nonpos_of_nonneg_of_nonpos h.1.hb.le h₂)) (mul_nonpos_of_nonneg_of_nonpos h.1.hc.le h₃)
  have hh := h.2
  unfold mass at hh
  simp only [localWeights] at he
  linarith only [he,hh]

theorem optimal_extreme (ht : 0 < t) (hz : Curvature t Z) (h : Optimal Z μ b) :
    Extreme (active Z b) μ b.u b.r := by
  have he : 0 < μ * mass (active Z b) (localWeights b.w) := h.2
  refine ⟨h.1.feasible,fun u r hu => (same_order he).mpr ?_⟩
  have h1 := signed_gap ht (fun j => hz (indices b j)) h.1 hu
  rw [mul_sub,sub_nonneg] at h1
  exact h1

theorem score_unique (ht : 0 < t) (hz : Curvature t Z) (h : Optimal Z μ b)
    (he : μ*u = μ*b.u) (hu : Feasible (active Z b) u r) : r = b.r := by
  have hmu := left_ne_zero_of_mul h.2.ne'
  rw [mul_left_cancel₀ hmu he] at hu
  exact same_quote ht (fun j => hz (indices b j)) h.1
    (right_ne_zero_of_mul h.2.ne') hu

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.optimal_local
#print axioms Kasumi.Impact.Envelope.Quadratic.directed_row
#print axioms Kasumi.Impact.Envelope.Quadratic.optimal_extreme
#print axioms Kasumi.Impact.Envelope.Quadratic.score_unique
