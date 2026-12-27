import ConditionAnyOrigin

/-! Any-origin calibrated channels exchange no information beyond the supplied pressure prefix and their readings. The guarantee is valid for the full lower-order history. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV
open Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem all_readings (ht : ∀ f∈P, (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error)
    (N : ℕ) (A : Train a) :
    sample D g y₀ α (jets N P) A (epochs P)-centers N P ∈ box (widths P) ↔
      ∀ f∈P, Match A f := by
  have h₀ : ∀ i, 0≤epochs P i := fun i => (ht _ (List.get_mem _ i)).1.1
  rw [physical D g y₀ α _ _ h₀]
  constructor
  · intro hh f hf
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact (decode_channel P N A i).mp (hh i)
  exact fun h i => (decode_channel P N A i).mpr (h _ (List.get_mem _ i))

theorem any_history (hr : anyOrigin (plain o) P grid η=some (some r)) :
    ∃ a, Basis o a ∧ ∀ T : Train a, Agrees D g y₀ α T o.s o.n (realRow o.raw) →
      let M := Observed D g y₀ α L hL o P (history D g y₀ α L hL T (o.n-1))
      Guarantee D g y₀ α L hL o grid η r M ∧
      ∀ R : ℚ, Classification (Attain D g y₀ α L hL M (qSteps (course o grid))) R
        (askAny (valid_any hr).2 R).outcome := by
  obtain ⟨a,h,ht,_,hg,hq⟩ := any_prefix_targets D g y₀ α L hL hr
  refine ⟨a,h,fun T hT => ?_⟩
  have he : MeasuredPrefix (a:=a) D g y₀ α o P=
      Observed D g y₀ α L hL o P (history D g y₀ α L hL T (o.n-1)) := by
    funext A
    rw [MeasuredPrefix,Observed,record,before D g y₀ α L hL h hT,all_readings D g y₀ α ht]
  rw [he] at hg hq
  exact ⟨hg,hq⟩

theorem any_strict (hr : anyOrigin (plain o) P grid η=some (some r)) (R : ℚ) :
    ∃ a, Basis o a ∧
    ((tightenAny (valid_any hr).2 R).isSome=true ↔ ∃ K<(R:ℝ), Attain D g y₀ α L hL
      (a:=a) (MeasuredPrefix D g y₀ α o P) (qSteps (course o grid)) K) ∧
    ∀ δ w, tightenAny (valid_any hr).2 R=some (δ,w) → 0<δ ∧ δ≤η ∧ w.joint<R ∧
      Guarantee D g y₀ α L hL o grid δ w (MeasuredPrefix (a:=a) D g y₀ α o P) := by
  obtain ⟨a,h,_,_,_,hq⟩ := any_prefix_targets D g y₀ α L hL hr
  refine ⟨a,h,(tighten_any_some _ R).trans (hq R).below,fun δ w hw => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := tighten_any_spec _ hw
  have hh : anyOrigin (plain o) P grid δ=some (some w) := by
    rw [anyOrigin,if_pos (valid_any hr).1]
    exact h₂
  obtain ⟨b,hb,_,_,hg,_⟩ := any_prefix_targets D g y₀ α L hL hh
  obtain rfl := same_basis h.model hb.model
  exact ⟨h₀,h₁,h₃,hg⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.all_readings
#print axioms Kasumi.Condition.any_history
#print axioms Kasumi.Condition.any_strict
