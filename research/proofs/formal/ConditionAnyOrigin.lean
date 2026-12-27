import ConditionGeneralStrict

/-! Full posterior guarantees for arbitrary signed origins, with independent sample times and widths. No convex posterior or consistent-data precondition is imposed. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {w : Option Summary}

def admissibleTime (o : PressureScan.Data) (P : List Device) :=
  decide (∀ f∈P, 0≤f.time ∧ f.time≤T o ∧ 0≤f.error)

def anyOrigin (o : PressureScan.Data) (P : List Device) (grid : List ℚ) (η : ℚ) :=
  if admissibleTime o P then broadSolve o (tests o P) grid η else none

theorem valid_any (hr : anyOrigin o P grid η=some w) :
    admissibleTime o P=true ∧ broadSolve o (tests o P) grid η=some w := by
  rw [anyOrigin] at hr
  split at hr
  · exact ⟨‹_›,hr⟩
  cases hr

theorem valid_time (h : Basis o a) (ht : admissibleTime o P=true) :
    ∀ f∈P, (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true ht f hf
  rw [←window_exact o h.model]
  exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,h₃⟩

theorem any_absent (hr : anyOrigin o P grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, Measured D g y₀ α o P A := by
  obtain ⟨a,h,hh⟩ := broad_absent (valid_any hr).2 D g y₀ α
  exact ⟨a,h,fun ⟨A,hA⟩ => hh ⟨A,(calibrated D g y₀ α h).mp hA⟩⟩

theorem any_prefix_absent (hr : anyOrigin (plain o) P grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, MeasuredPrefix D g y₀ α o P A := by
  obtain ⟨a,h,hh⟩ := any_absent D g y₀ α hr
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  exact ⟨a,hv,fun ⟨A,hA⟩ => hh ⟨A,(unrestricted D g y₀ α hv).mpr hA⟩⟩

theorem any_direct_targets (hr : anyOrigin o P grid η=some (some r)) :
    ∃ a, Basis o a ∧ (∀ f∈P, (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error) ∧
    r.finding.yes=true ∧ Guarantee D g y₀ α L hL o grid η r (Measured (a:=a) D g y₀ α o P) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (Measured (a:=a) D g y₀ α o P)
        (qSteps (course o grid))) R (askAny (valid_any hr).2 R).outcome := by
  obtain ⟨a,h,hy,hg,hq⟩ := broad_targets D g y₀ α L hL (valid_any hr).2
  have hm : Measured (a:=a) D g y₀ α o P=Conforms D g y₀ α o (tests o P) :=
    funext fun _ => propext (calibrated D g y₀ α h)
  rw [←hm] at hg hq
  exact ⟨a,h,valid_time h (valid_any hr).1,hy,hg,hq⟩

theorem any_prefix_targets (hr : anyOrigin (plain o) P grid η=some (some r)) :
    ∃ a, Basis o a ∧ (∀ f∈P, (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error) ∧
    r.finding.yes=true ∧ Guarantee D g y₀ α L hL o grid η r (MeasuredPrefix (a:=a) D g y₀ α o P) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (MeasuredPrefix (a:=a) D g y₀ α o P)
        (qSteps (course o grid))) R (askAny (valid_any hr).2 R).outcome := by
  obtain ⟨a,h,ht,hy,hg,hq⟩ := any_direct_targets D g y₀ α L hL hr
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  have hm : Measured (a:=a) D g y₀ α (plain o) P=MeasuredPrefix D g y₀ α o P :=
    funext fun _ => propext (unrestricted D g y₀ α hv)
  rw [hm] at hg hq
  exact ⟨a,hv,ht,hy,⟨hg.range,hg.schedule,hg.time,hg.consistent,hg.witness,hg.closure,
    hg.bound,hg.excess⟩,hq⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.valid_any
#print axioms Kasumi.Condition.valid_time
#print axioms Kasumi.Condition.any_absent
#print axioms Kasumi.Condition.any_prefix_absent
#print axioms Kasumi.Condition.any_direct_targets
#print axioms Kasumi.Condition.any_prefix_targets
