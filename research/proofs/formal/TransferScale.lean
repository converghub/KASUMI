import TransferAxis

/-! The two bounds squeeze the exact asymptotic constant as the noise vanishes. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}


theorem mean_value (hn : 2≤N) (hv : Admits a v) :
    ∃ z, Admits a z ∧ axis a N v=4*N*((v-a.lo)/4)^N*pole N z := by
  rcases hv.1.eq_or_lt with h|h
  · refine ⟨a.lo,left a,?_⟩
    simp [←h,zero_axis hn,zero_pow (by omega : N≠0)]
  obtain ⟨z,hz,he⟩ := piece hn (left a) hv h
  rw [mass_eq N hv,mass_eq N (left a),zero_axis hn,sub_zero,sub_self,zero_div,
    zero_pow (by omega : N≠0),mul_zero,sub_zero] at he
  exact ⟨z,hz,he⟩

theorem scales (hn : 2≤N) (hv : Admits a v) :
    axis a N v ∈ Icc (4*(N:ℝ)*((v-a.lo)/4)^N*pole N v)
      (4*(N:ℝ)*((v-a.lo)/4)^N*pole N a.lo) := by
  have hh : Admits (chart a v) v := ⟨hv.1,(end_eq hv).ge⟩
  obtain ⟨z,hz,he⟩ := mean_value hn hh
  rw [axis,show chart (chart a v) v=chart a v by rfl] at he
  have hb := pole_limits N z hz
  rw [end_eq hv] at hb
  have hc : 0≤(v-a.lo)/4 := by linarith only [hv.1]
  rw [axis,he]
  change _ ∈ Icc (4*(N:ℝ)*((v-a.lo)/4)^N*_) (4*(N:ℝ)*((v-a.lo)/4)^N*_)
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (by change 0≤4*(N:ℝ)*((v-a.lo)/4)^N;positivity),
    mul_le_mul_of_nonneg_left hb.2 (by change 0≤4*(N:ℝ)*((v-a.lo)/4)^N;positivity)⟩

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.mean_value
#print axioms Kasumi.Buried.Moment.Higher.Transfer.scales
