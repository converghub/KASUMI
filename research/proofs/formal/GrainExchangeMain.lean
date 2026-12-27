import GrainExchangeUniform
import GrainExchangeRescue
import GrainExchangeDistance

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Public statements for one frozen-pose exchange. Kinetic quantities
are twice the energy. The real proposal, integer acceptance rule, and
implicit drag solve are distinct algorithms with distinct guarantees. -/

theorem proposal_result (hc : Closed a.grid u) (d : Point B → ℝ)
    (hd : ∀ q, factor a q ≤ d q) {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ ≤ 2)
    (b : B → V) (x : C → V) (y : F → V) (hg : FaceAligned a.grid x y) :
    let J := trial a u z d θ
    let P := spread a.map J
    reduction a u z J = floorPay a u z d θ + allowance a d J +
      populationGap a.body J + mixing a J + clamping a J ∧
    0 ≤ floorPay a u z d θ ∧ 0 ≤ allowance a d J ∧
    0 ≤ populationGap a.body J ∧ 0 ≤ mixing a J ∧ 0 ≤ clamping a J ∧
    floorPay a u z d θ ≤ reduction a u z J ∧
    linearDrift a u z J P = 0 ∧
    angularDrift a u z b y J P = geometryError a b x J ∧
    (GatherExact a b x → angularDrift a u z b y J P = 0) := by
  have hp (q) := (factor_pos a q).trans_le (hd q)
  obtain ⟨h₁,h₃,h₄⟩ := split_nn a (trial a u z d θ)
  exact ⟨trial_ledger _ _ _ hc d hd θ,trial_floor_nn _ _ _ _ hp h₀ h₂,
    allowance_nn a d hd _,h₁,h₃,h₄,trial_lower _ _ _ hc d hd θ,
    linear_conserved _ _ _ _,angular_error _ _ _ _ _ _ _ hg,
    angular_conserved _ _ _ _ _ _ _ hg⟩

theorem guarded_result (hc : Closed a.grid u) (r : C → ℝ) (hr : Covers a r)
    (A : C → Point B → V) (h : Supp a A) :
    let T := accepted a u z r A
    let L := ∑ q, max 0 (markerMargin a u z r A q)
    depositLoss a u z T = L + (∑ q, markerVariance a T q) +
        (∑ i, (depositVariance a T i + loadSurplus a T r i)) +
        populationGap a.body (columnSum T) + faceGap a.grid a.cell (rowSum T) ∧
      0 ≤ L ∧ L ≤ depositLoss a u z T ∧
      linearDrift a u z (columnSum T) (rowSum T) = 0 ∧
      (∀ keep, netMargin a u z r (retain A keep) ≤ L) := by
  have hs : Supp a (accepted a u z r A) := retained_support _ _ h _
  have he : netMargin a u z r (accepted a u z r A) =
      ∑ q, max 0 (markerMargin a u z r A q) := by simp only [netMargin,accepted_margin]
  refine ⟨?_,sum_nonneg (fun _ _ => le_max_left _ _),accepted_lower _ _ _ _ _ hc hr h,
    deposit_conserved _ _ _ _,?_⟩
  · rw [marker_ledger _ _ _ r _ hc hs,he]
  · intro keep
    exact (mask_best _ _ _ _ _ keep).trans_eq he

theorem solver_result (hc : Closed a.grid u) (d : Point B → ℝ)
    (hg : ∀ q, factor a q ≤ d q) (n : ℕ) (hn : 1 ≤ n) :
    let J := iterate a u z d 0 n
    index a u z d 0 ≤ ceilingSteps a ∧
      (stuck a u z J ↔ index a u z d 0 ≤ n) ∧
      floorPay a u z d 1 ≤ reduction a u z J ∧
      reduction a u z J ≤ reduction a u z (iterate a u z d 0 (n+1)) ∧
      linearDrift a u z J (spread a.map J) = 0 := by
  have hd (q) := (factor_pos a q).trans_le (hg q)
  exact ⟨finite_steps a u z d 0 hd hc,slip_cg_iff a u z d 0 hd hc n,
    prefix_decrease a u z d hd hc hg n hn,sticking_monotone a u z d hd hc (Nat.le_succ n),
    linear_conserved _ _ _ _⟩

theorem implicit_result (hc : Closed a.grid u) (d : Point B → ℝ)
    (hg : ∀ q, factor a q ≤ d q) {t : ℝ} (ht : 0 < t)
    (J : Impulses B) (w : F → ℝ) (v : B → Motion) {b c : ℝ} (hb : 0 < b) (hc' : 0 < c) :
    let K := implicitImpulse a u z d t
    (∀ Y, dragLaw a u z d t Y ↔ Y = K) ∧
      implicitTrial a u z d t (ceilingSteps a) = K ∧
      stateError a u z J K ≤ residualSq a u z d t J / stateCap t ∧
      observedDistance a u z w v K ≤ observedCap a u z d t w v J b ∧
      |(totalK a u z - totalK a w v) - reduction a u z K| ≤
        c*totalK a w v + (1+1/c)*observedCap a u z d t w v J b := by
  have hd (q) := (factor_pos a q).trans_le (hg q)
  have h := (drag_unique a u z d t _ hd ht).mpr rfl
  exact ⟨fun Y => drag_unique a u z d t Y hd ht,drag_finite a u z d t hd ht hc,
    window_bound _ _ _ _ _ _ _ hg ht h,observed_bound a u z d t w v J hg ht hb,
    observed_loss_bound a u z d t w v J hg ht hb hc'⟩

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.proposal_result
#print axioms Kasumi.GrainExchange.guarded_result
#print axioms Kasumi.GrainExchange.solver_result
#print axioms Kasumi.GrainExchange.implicit_result
