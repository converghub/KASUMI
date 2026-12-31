import GeneralCompact

/-! Residual-based compactness and an identification criterion for a
sequence of reconstructed flows. This concerns tested values alone. -/
noncomputable section
namespace Kasumi.General.Limit
open Coupled Filter
open scoped Topology

variable {Ω : Type*} {C E I : ℕ → Type*}
  [∀ n, Fintype (C n)] [∀ n, MeasurableSpace (E n)] [∀ n, Fintype (I n)]
  (p : ∀ n, Flow (C n) (E n) (I n)) (φ : Ω → Scalar)

def heats (n : ℕ) (w : Ω) : Fin 5 → ℝ :=
  let g := (p n).geo
  let f := φ w
  ![g.sheet f (p n).shock, g.body f (p n).drag, g.body f ((p n).visc false),
    g.body f ((p n).visc true), g.sheet f (p n).slip]

def net (n : ℕ) (w : Ω) :=
  (p n).growth (φ w) + (p n).outflow (φ w) - (p n).reversible (φ w)

variable (ε : ∀ n, C n → X → I n → Bulk.Row) (β : ∀ n, E n → ℝ)
def budget (n : ℕ) (w : Ω) :=
  (p n).geo.body (fun x => |φ w x|) ((p n).allowance (ε n)) +
    (p n).geo.sheet (fun x => |φ w x|) (β n)

structure Refinement (b : Ω → ℝ) : Prop where
  approx : ∀ n, Reconstruction (p n)
  test : ∀ n w, Test (p n).geo.zone (φ w)
  finite : ∀ n w, FiniteHeat (p n) (φ w)
  bulk : ∀ n c, ∀ᵐ x ∂MeasureTheory.volume.restrict ((p n).geo.cell c),
    ∀ i j, |((p n).atPoint c x i).residuals j| ≤ ε n c x i j
  face : ∀ n, ∀ᵐ a ∂(p n).geo.surface, |(p n).surfaceError a| ≤ β n a
  vb : ∀ n w, (p n).geo.bulkOK (φ w) (p n).volumeError
  sb : ∀ n w, (p n).geo.areaOK (φ w) (p n).surfaceError
  ib : ∀ n w, (p n).geo.bulkOK (fun x => |φ w x|) ((p n).allowance (ε n))
  ia : ∀ n w, (p n).geo.areaOK (fun x => |φ w x|) (β n)
  sign : ∀ n w i, 0 ≤ heats p φ n w i
  small : ∀ w, Tendsto (fun n => budget p φ ε β n w) atTop (𝓝 0)
  storage : ∀ w, Tendsto (fun n => net p φ n w) atTop (𝓝 (b w))

variable {p φ ε β} {b : Ω → ℝ}

theorem total_limit (h : Refinement p φ ε β b) (w : Ω) :
    Tendsto (fun n => ∑ i, heats p φ n w i) atTop (𝓝 (b w)) := by
  have bound (n : ℕ) := abs_le.mp (tested_bound (h.approx n) (h.test n w)
    (h.finite n w) (h.vb n w) (h.sb n w) (ε n) (β n) (h.bulk n) (h.face n)
    (h.ib n w) (h.ia n w))
  have e (n : ℕ) : (p n).imbalance (φ w) = net p φ n w - ∑ i, heats p φ n w i := by
    simp [Flow.imbalance, net, heats, Fin.sum_univ_succ]
    ring
  have l := (h.storage w).sub (h.small w)
  have u := (h.storage w).add (h.small w)
  rw [sub_zero] at l
  rw [add_zero] at u
  apply l.squeeze u
  all_goals
    intro n
    have v := bound n
    rw [e] at v
    dsimp only [budget]
    linarith only [v.1, v.2]

variable [Countable Ω]

theorem subsequence (h : Refinement p φ ε β b) :
    ∃ a : Samples Ω, Valid b a ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (heats p φ ∘ s) atTop (𝓝 a) :=
  extract h.sign (total_limit h)

theorem convergence {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {z : Z} {f : Samples Ω → Z} (h : Refinement p φ ε β b) (hf : Continuous f)
    (hz : Tendsto (f ∘ heats p φ) atTop (𝓝 z))
    (uniq : ∀ a a', Valid b a → Valid b a' → f a = z → f a' = z → a = a') :
    ∃ a, Valid b a ∧ f a = z ∧ Tendsto (heats p φ) atTop (𝓝 a) :=
  identify h.sign (total_limit h) hf hz uniq

end Kasumi.General.Limit
#print axioms Kasumi.General.Limit.total_limit
#print axioms Kasumi.General.Limit.subsequence
#print axioms Kasumi.General.Limit.convergence
