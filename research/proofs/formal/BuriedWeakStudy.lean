import BuriedWeakMeasured

/-! Two different vortical entropy solutions with identical coarse histories at every transverse coordinate, a full laboratory Mach range in a common setup, and a sharp sensor separation threshold. -/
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

open scoped Classical
variable {d x : ℝ} {n : ℕ} (K : Fits a d n x) (ξ z : ℝ)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α r : ℝ) (ha : α ≠ 0) (hr : r^2=1)

theorem full_range (T : Train a) (ha : α ≠ 0) (hr : r^2=1) :
    let Q := commonSetup L hL α r
    WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
      ∀ k t, t ∈ times a → ∀ y M : ℝ, 0 ≤ M → ∃ z,
        TracedShock Q T ξ k r t (y,z) ∧
        ∀ i, FrontHeat.mach (g L hL i) (incoming Q T k r t (y,z) i) = M ∧
          normalMach (g L hL i) (normalIn Q.D r (T.points.get k)) (incoming Q T k r t (y,z) i) =
            Real.sqrt ((3*T.points.get k+1)/4) := by
  obtain ⟨hw,hv,he⟩ := fixed_setup T ξ L hL α r ha hr
  refine ⟨hw,hv,?_⟩
  intro k t ht y M hm
  obtain ⟨z,hz,hM⟩ := he k t ht y M hm
  exact ⟨z,hz,fun i => ⟨hM i,relative_Mach _ T k r t (y,z) hr i⟩⟩

include ha hr
theorem sharp_vortical_array {β : Type*} (channel : β → Channel a n) (ε : β → ℝ)
    (hn : 1 ≤ n) (hy : t ∈ times a) (he : ∀ b, 0 ≤ ε b) :
    let Q := commonSetup L hL α r
    (∀ e, let T := train K e
          WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
            ∀ k t, t ∈ times a → ∀ y M : ℝ, 0 ≤ M → ∃ z,
              TracedShock Q T ξ k r t (y,z) ∧
              ∀ i, FrontHeat.mach (g L hL i) (incoming Q T k r t (y,z) i) = M ∧
                normalMach (g L hL i) (normalIn Q.D r (T.points.get k))
                  (incoming Q T k r t (y,z) i) = Real.sqrt ((3*T.points.get k+1)/4)) ∧
    (∀ w, twinHistory Q K w false = twinHistory Q K w true) ∧
    twinHeat Q K z t false - twinHeat Q K z t true = 64*t*separated d n x ∧
    IsLeast (arrayRisk (twinHistory Q K z) (observed Q K ξ channel) (twinHeat Q K z t) ε)
      (if separates channel ε d then 0 else 32*t*separated d n x) := by
  let Q := commonSetup L hL α r
  exact ⟨fun e => full_range ξ L hL α r (train K e) ha hr,
    fun w => same_history Q.D Q.b w Q.α Q.L Q.hL K hn,
    twin_gap Q K z hn hy,sharp_array Q K ξ z channel ε continuous_id hn hy he⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.full_range
#print axioms Kasumi.BuriedWeak.sharp_vortical_array
