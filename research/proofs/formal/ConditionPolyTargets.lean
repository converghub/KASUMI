import ConditionPolynomial

/-! Consistency, full uncertainty certificates, exact threshold decisions and strict synthesis for polynomial constraints in the physical readings. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : List Constraint}

theorem impossible_data (hr : polynomialSolve o J grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, sensorData D g y₀ α o J A := by
  obtain ⟨hv,hp⟩ := polynomial_checked hr
  obtain ⟨a,h,hh⟩ := broad_absent hp D g y₀ α
  exact ⟨a,h,fun ⟨A,hA⟩ => hh ⟨A,(sensor_equiv D g y₀ α h hv).mp hA⟩⟩

theorem impossible_prefix (hr : polynomialSolve (plain o) J grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, sensorPrefix D g y₀ α o J A := by
  obtain ⟨a,h,hh⟩ := impossible_data D g y₀ α hr
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  exact ⟨a,hv,fun ⟨A,hA⟩ => hh ⟨A,(sensor_iff D g y₀ α hv).mpr hA⟩⟩

theorem polynomial_data (hr : polynomialSolve o J grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL o grid η r (sensorData (a:=a) D g y₀ α o J) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (sensorData (a:=a) D g y₀ α o J)
        (qSteps (course o grid))) R (askAny (polynomial_checked hr).2 R).outcome := by
  obtain ⟨hv,hp⟩ := polynomial_checked hr
  obtain ⟨a,h,hy,hg,hq⟩ := broad_targets D g y₀ α L hL hp
  have hm : sensorData (a:=a) D g y₀ α o J=Conforms D g y₀ α o (convertAll o J) :=
    funext fun _ => propext (sensor_equiv D g y₀ α h hv)
  rw [←hm] at hg hq
  exact ⟨a,h,hy,hg,hq⟩

theorem polynomial_prefix (hr : polynomialSolve (plain o) J grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL o grid η r (sensorPrefix (a:=a) D g y₀ α o J) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (sensorPrefix (a:=a) D g y₀ α o J)
        (qSteps (course o grid))) R (askAny (polynomial_checked hr).2 R).outcome := by
  obtain ⟨a,h,hy,hg,hq⟩ := polynomial_data D g y₀ α L hL hr
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  have hm : sensorData (a:=a) D g y₀ α (plain o) J=sensorPrefix D g y₀ α o J :=
    funext fun _ => propext (sensor_iff D g y₀ α hv)
  rw [hm] at hg hq
  exact ⟨a,hv,hy,⟨hg.range,hg.schedule,hg.time,hg.consistent,hg.witness,hg.closure,
    hg.bound,hg.excess⟩,hq⟩

theorem polynomial_strict (hr : polynomialSolve (plain o) J grid η=some (some r)) (R : ℚ) :
    ∃ a, Basis o a ∧
    ((tightenAny (polynomial_checked hr).2 R).isSome=true ↔
      ∃ K<(R:ℝ), Attain D g y₀ α L hL (a:=a) (sensorPrefix D g y₀ α o J)
        (qSteps (course o grid)) K) ∧
    ∀ δ w, tightenAny (polynomial_checked hr).2 R=some (δ,w) → 0<δ ∧ δ≤η ∧ w.joint<R ∧
      Guarantee D g y₀ α L hL o grid δ w (sensorPrefix (a:=a) D g y₀ α o J) := by
  obtain ⟨a,h,_,_,hq⟩ := polynomial_prefix D g y₀ α L hL hr
  refine ⟨a,h,(tighten_any_some _ R).trans (hq R).below,fun δ w hw => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := tighten_any_spec _ hw
  have hh : polynomialSolve (plain o) J grid δ=some (some w) := by
    rw [polynomialSolve,if_pos (polynomial_checked hr).1]
    exact h₂
  obtain ⟨b,hb,_,hg,_⟩ := polynomial_prefix D g y₀ α L hL hh
  obtain rfl := same_basis h.model hb.model
  exact ⟨h₀,h₁,h₃,hg⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.impossible_data
#print axioms Kasumi.Condition.impossible_prefix
#print axioms Kasumi.Condition.polynomial_data
#print axioms Kasumi.Condition.polynomial_prefix
#print axioms Kasumi.Condition.polynomial_strict
