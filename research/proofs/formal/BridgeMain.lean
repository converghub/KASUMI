import BridgeFive

/-! The whole family and its observations, in a single statement.
M is measured in the laboratory at the initial upstream origin.
N is relative to the front and is strictly supersonic. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set

variable {N : ℝ} (hN : 1 < N) (V : ℝ)

structure Interaction (c : ℝ) : Prop where
  both_sides : ∀ t ∈ Icc 0 (duration (scale hN)), ∀ x,
    (∃ r, Coupled (scale hN) (left hN V c) t x r) ∧
    (∃ r, Coupled (scale hN) (right hN V c) t x r)
  traces : ∀ t (x : X), x 0 = V*t → ∀ i,
    FrontHeat.Admissible (material i) normal V (left hN V c t x i) (right hN V c t x i)
  distribution : WeakWindow hN V (joined hN V c)
  irreversible : ∀ t (x : X), x 0 = V*t →
    0 < FrontHeat.shock gas normal V (left hN V c t x 0) (right hN V c t x 0) ∧
    0 < entropyJump hN V t x
  dissipation : ∀ t ∈ Icc 0 (duration (scale hN)), ∀ x,
    let q := joined hN V c t x
    (∀ i j, i ≠ j → 0 < conduct q i j) ∧
    (∀ i j, i ≠ j → theta q i ≠ theta q j) ∧
    0 < drag (scale hN) q ∧ 0 < production (scale hN) q
  thermal : ∀ t ∈ Icc 0 (duration (scale hN)), ∀ a b, 0 < a → 0 < b →
    ∀ yz, (ledger hN V a b c t yz).closes

theorem interaction {c : ℝ} (hc : c ≤ 1) : Interaction hN V c := by
  refine ⟨?_,contact hN V c,weak hN V hc,fun t x hx => (jump hN V t x hx).2,?_,
    fun _ ht _ _ ha hb yz => balanced hN V ha hb hc ht yz⟩
  · intro t ht x
    obtain ⟨a,b⟩ := both hN hc ht.1 ht.2
    exact ⟨solves_layer a V x,solves_layer b V x⟩
  intro t ht x
  obtain ⟨a,b,_,d⟩ := active hN V hc ht x
  exact ⟨a,b,d⟩

theorem all_mach {M : ℝ} (hM : 0 ≤ M) :
    let v := M-N
    let u := joined hN v
    let A := scale hN
    let T := duration A
    let q := u 0 0 0
    0 < T ∧ mach material q = M ∧
    Real.sqrt (((q 0).v 0-v)^2*(q 0).ρ/(gas.γ*(q 0).p)) = N ∧
    (0 < spinZ (air (up N hN) v) 0 0 ∧
      spinZ (air (up N hN) v) 0 0 < spinZ (air (down N hN) v) 0 0) ∧
    (∀ c ∈ Icc (0:ℝ) 1, Interaction hN v c ∧ data A (u c) = data A (u 0)) ∧
    u 0 0 = u 1 0 ∧ u 0 ≠ u 1 ∧
    (∀ t ∈ Ioc 0 T, ∀ x, cumulative A (u 0) t x < cumulative A (u 1) t x) ∧
    ∀ t ∈ Icc 0 T, ∀ x r, ((∃ F, Unassisted hN v t x F r) ↔ blind t ≤ r) ∧
      ∀ ε, 0 ≤ ε → ((∃ F, Safe hN v t x ε F r) ↔ risk t ε ≤ r) := by
  have h := incoming hM hN
  have he := same_data hN (M-N) zero_le_one (e:=1) le_rfl
  have hq : joined hN (M-N) 0 0 0 = left hN (M-N) 0 0 0 := by simp [joined]
  refine ⟨interval_pos hN,?_,?_,observed_amplification hN _,
    fun _ hc => ⟨interaction hN _ hc.2,same_data hN _ hc.2 zero_le_one⟩,
    congrArg Prod.fst he,?_,fun _ ht x => separation hN _ ht.1 ht.2 x,
    fun _ ht x r => ⟨unassisted hN _ ht x r,fun _ hε => sharp hN _ ht hε x r⟩⟩
  · rw [hq]
    exact h.1
  · rw [hq]
    exact h.2
  intro eq
  have p := separation hN (M-N) (interval_pos hN) le_rfl 0
  rw [eq] at p
  exact lt_irrefl _ p

theorem example_two :
    let t := Real.log (27/26)
    t ∈ Ioc 0 (duration (scale (N:=2) (by norm_num))) ∧
    amount 0 t = 53/729 ∧ amount 1 t = 10024/133225 ∧
    blind t = 246571/194242050 ∧ risk t (1/10000) = 259973/1350000000 := by
  have ht : Real.log (27/26) ≤ 1/26 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 27/26) using 1
    norm_num
  have hd : d (Real.log (27/26)) = 26/27 := by
    rw [d,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  refine ⟨⟨Real.log_pos (by norm_num),?_⟩,?_⟩
  · simpa [duration,scale,mach_two.2.2.2,show (1:ℝ)/(8*(5/4+2)) = 1/26 by norm_num] using ht
  norm_num [risk,floorSlip,blind,amount,slip,hd]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.interaction
#print axioms Kasumi.Bridge.all_mach
#print axioms Kasumi.Bridge.example_two
