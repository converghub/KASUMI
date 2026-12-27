import RealCenterThreshold

/-! Apply the same physical threshold test to calibrated moments and polynomial constraints. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)
variable {grid : List ℚ} {η : ℚ} {r : Summary} {R : ℚ}

variable {P : List Device} {J : List Constraint}
theorem devices (hr : anyOrigin o P grid η=some (some r)) :
    ∃ a, Basis o a ∧ (∀ f∈P, (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error) ∧
    r.finding.yes=true ∧ Guarantee D g y₀ α L hL o grid η r (Measured (a:=a) D g y₀ α o P) ∧
    ∀ R : ℚ, Classification (Physical D g y₀ α L hL (Measured (a:=a) D g y₀ α o P)
        (qSteps (course o grid))) R (query (valid_any hr).2 R) := by
  obtain ⟨a,h,hy,hg,hq⟩ := polynomial_bands D g y₀ α L hL (valid_any hr).2
  have hm : Measured (a:=a) D g y₀ α o P=Conforms D g y₀ α o (tests o P) :=
    funext fun _ => propext (calibrated D g y₀ α h)
  rw [←hm] at hg hq
  exact ⟨a,h,valid_time h (valid_any hr).1,hy,hg,hq⟩

theorem devices_prefix (hr : anyOrigin (plain o) P grid η=some (some r)) :
    ∃ a, Basis o a ∧ (∀ f∈P, (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error) ∧
    r.finding.yes=true ∧ Guarantee D g y₀ α L hL o grid η r (MeasuredPrefix (a:=a) D g y₀ α o P) ∧
    ∀ R : ℚ, Classification (Physical D g y₀ α L hL (MeasuredPrefix (a:=a) D g y₀ α o P)
        (qSteps (course o grid))) R (query (valid_any hr).2 R) := by
  obtain ⟨a,h,ht,hy,hg,hq⟩ := devices D g y₀ α L hL hr
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  have hm : Measured (a:=a) D g y₀ α (plain o) P=MeasuredPrefix D g y₀ α o P :=
    funext fun _ => propext (unrestricted D g y₀ α hv)
  rw [hm] at hg hq
  exact ⟨a,hv,ht,hy,⟨hg.range,hg.schedule,hg.time,hg.consistent,hg.witness,hg.closure,
    hg.bound,hg.excess⟩,hq⟩

theorem sensors (hr : polynomialSolve o J grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL o grid η r (sensorData (a:=a) D g y₀ α o J) ∧
    ∀ R : ℚ, Classification (Physical D g y₀ α L hL (sensorData (a:=a) D g y₀ α o J)
        (qSteps (course o grid))) R (query (polynomial_checked hr).2 R) := by
  obtain ⟨hv,hp⟩ := polynomial_checked hr
  obtain ⟨a,h,hy,hg,hq⟩ := polynomial_bands D g y₀ α L hL hp
  have hm : sensorData (a:=a) D g y₀ α o J=Conforms D g y₀ α o (convertAll o J) :=
    funext fun _ => propext (sensor_equiv D g y₀ α h hv)
  rw [←hm] at hg hq
  exact ⟨a,h,hy,hg,hq⟩

theorem sensors_prefix (hr : polynomialSolve (plain o) J grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL o grid η r (sensorPrefix (a:=a) D g y₀ α o J) ∧
    ∀ R : ℚ, Classification (Physical D g y₀ α L hL (sensorPrefix (a:=a) D g y₀ α o J)
        (qSteps (course o grid))) R (query (polynomial_checked hr).2 R) := by
  obtain ⟨a,h,hy,hg,hq⟩ := sensors D g y₀ α L hL hr
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  have hm : sensorData (a:=a) D g y₀ α (plain o) J=sensorPrefix D g y₀ α o J :=
    funext fun _ => propext (sensor_iff D g y₀ α hv)
  rw [hm] at hg hq
  exact ⟨a,hv,hy,⟨hg.range,hg.schedule,hg.time,hg.consistent,hg.witness,hg.closure,
    hg.bound,hg.excess⟩,hq⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.devices
#print axioms Kasumi.Condition.RealCenter.devices_prefix
#print axioms Kasumi.Condition.RealCenter.sensors
#print axioms Kasumi.Condition.RealCenter.sensors_prefix
