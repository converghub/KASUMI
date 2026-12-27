import BuriedWeakSolution

/-! Two quantifier orders. Prescribe an arbitrary laboratory and supersonic relative pair at one marked shock. Alternatively keep a single setup and vary the transverse location for laboratory Mach. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

def ofNormal (N : ℝ) := (4*N^2-1)/3

theorem ofNormal_strong {N : ℝ} (hn : 1 < N) : 1 < ofNormal N := by
  unfold ofNormal
  nlinarith

theorem arbitrary_pair (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α β : ℝ) (ha : α ≠ 0)
    (r : ℝ) (hr : r^2=1) (u : Cross) {M N : ℝ} (hm : 0 ≤ M) (hn : 1 < N) :
    ∃ (a : Range) (T : Train a) (k : Index T) (Q : Setup) (t : ℝ),
      t ∈ Ioo 0 (window a) ∧ Q.L=L ∧ Q.α=α ∧ WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
      TracedShock Q T ξ k r t u ∧
      ∀ i, FrontHeat.mach (g Q.L Q.hL i) (incoming Q T k r t u i) = M ∧
        normalMach (g Q.L Q.hL i) (normalIn Q.D r (T.points.get k)) (incoming Q T k r t u i) = N := by
  let a : Range := ⟨ofNormal N,ofNormal N,ofNormal_strong hn,le_rfl⟩
  have hv : ∀ z ∈ [ofNormal N], Admits a z := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst z
    exact ⟨le_rfl,le_rfl⟩
  let T : Train a := ⟨[ofNormal N],hv⟩
  let k : Index T := ⟨0,Nat.zero_lt_one⟩
  let t := window a/2
  have ht : t ∈ Ioo 0 (window a) := ⟨half_pos (window_pos a),half_lt_self (window_pos a)⟩
  let Q := marked T k r t L hL α β M u.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    all_lab_mach T ξ L hL α β ha k r hr (Ioo_subset_Icc_self ht) u hm
  exact ⟨a,T,k,Q,t,ht,rfl,rfl,h₁,h₂,h₃,fun i =>
    ⟨(h₄ i).1,prescribed_relative Q T k r t u hn rfl hr i⟩⟩

def commonSetup (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α r : ℝ) : Setup := ⟨r,id,α,L,hL⟩

theorem fixed_setup (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α r : ℝ) (ha : α ≠ 0)
    (hr : r^2=1) :
    let Q := commonSetup L hL α r
    WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
      ∀ k t, t ∈ times a → ∀ y M : ℝ, 0 ≤ M → ∃ z,
        TracedShock Q T ξ k r t (y,z) ∧
        ∀ i, FrontHeat.mach (g L hL i) (incoming Q T k r t (y,z) i) = M := by
  let Q := commonSetup L hL α r
  have hc : ContDiff ℝ 1 Q.b := contDiff_id
  have hv := vortical_solution Q T ξ hc ha
  refine ⟨hv.1,hv.2,?_⟩
  intro k t ht y M hm
  obtain ⟨z,hz⟩ := all_at_fixed_setup Q T k r t rfl Function.surjective_id y hm
  exact ⟨z,physical_shock Q T ξ k r t _ hc.continuous hr ht,hz⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.ofNormal_strong
#print axioms Kasumi.BuriedWeak.arbitrary_pair
#print axioms Kasumi.BuriedWeak.fixed_setup
