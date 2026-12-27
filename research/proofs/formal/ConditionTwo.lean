import ConditionSupport
import ConditionSynergy

/-! At most two actual calibrated pressure readings retain the entire posterior when all origins are below the pressure range. This is sharp even for two tiles and positive noise widths. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem two_measurements (h : Basis o a) (hp : Okay a P) (hn : P≠[]) :
    ∃ f∈P, ∃ b∈P, ∀ A : Train a,
      Measured D g y₀ α o P A ↔ Measured D g y₀ α o [f,b] A := by
  have ht : tests o P≠[] := by simp [as_list,hn]
  obtain ⟨u,hu,v,hv,hm⟩ := two_support (oriented h hp) ht
  rw [as_list] at hu hv
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  refine ⟨f,hf,b,hb,fun A => ?_⟩
  rw [Measured,Measured]
  refine and_congr_right fun ha => ?_
  have hv := pinned_of_fits D g y₀ α h ha
  have hz := (hold_at h _).mpr ⟨A,hv⟩
  specialize hm (Buried.product A)
  simp only [Allow,hz,true_and,readings hv P,List.forall_mem_cons,signal_exact hv hf,
    signal_exact hv hb] at hm
  simpa using hm

theorem two_prefix (h : Basis o a) (hp : Okay a P) (hn : P≠[]) :
    ∃ f∈P, ∃ b∈P, ∀ A : Train a,
      MeasuredPrefix D g y₀ α o P A ↔ MeasuredPrefix D g y₀ α o [f,b] A := by
  obtain ⟨f,hf,b,hb,hh⟩ := two_measurements D g y₀ α (plain_basis h) hp hn
  exact ⟨f,hf,b,hb,fun _ => (unrestricted D g y₀ α h).symm.trans
    ((hh _).trans (unrestricted D g y₀ α h))⟩

theorem two_necessary :
    DuoTarget D g y₀ α L hL [duoQuadratic,duoCubic] 0 ∧
      ¬DuoTarget D g y₀ α L hL [duoQuadratic] 0 ∧ ¬DuoTarget D g y₀ α L hL [duoCubic] 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := synergy D g y₀ α L hL 0
  exact ⟨h₃.mpr le_rfl,fun h => (by norm_num : ¬(1:ℝ)/882≤0) (h₁.mp h),
    fun h => (by norm_num : ¬(256:ℝ)/24255≤0) (h₂.mp h)⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.two_measurements
#print axioms Kasumi.Condition.two_prefix
#print axioms Kasumi.Condition.two_necessary
