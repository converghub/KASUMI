import shear_axial
import shear_closed
import shear_separation
import shear_shock
import shear_unique

/-! Mechanical balance per unit reference area for each longitudinal branch.
Heating is determined by the separate constitutive terms of the solution. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Kasumi.Release Kasumi.Coupled

def totalHeat (b : Branch) (s : State) :=
  thinHeat b + resistance s 1 + fluidHeat s 1 + solidHeat s 1 + friction (contactP b) s 1

theorem five_balance (b : Branch) {s : State} (hs : Model (contactP b) s)
    {z : Transmission.Probe} (hz : Covers b z) :
    axialChange b z + totalStored s 1 - totalStored s 0 + totalHeat b s = axialSupply := by
  unfold totalHeat
  linarith only [axial_work hz,shear_balance hs (t := 1) (by norm_num)]

theorem position_error (b : Branch) {N : ℕ} (hn : 0 < N)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : Vec) (i : Axis) :
    |position b (wave (contactP b) (interp N)) t X i -
      position b (response (contactP b)) t X i| ≤ 2*t*(1/(N:ℝ))^4 := by
  obtain ⟨hf,hs,_⟩ := grid_displacements (in_range b) hn ht (X 0)
  have ha : 0 ≤ t*(1/(N:ℝ))^4 := mul_nonneg ht.1 (by positivity)
  have hz : 0 ≤ 2*t*(1/(N:ℝ))^4 := by linarith only [ha]
  have he : |lateralShift (wave (contactP b) (interp N)) t (X 0) -
      lateralShift (response (contactP b)) t (X 0)| ≤ 2*t*(1/(N:ℝ))^4 := by
    rw [shift_layers,shift_layers]
    dsimp only [displacement,response,wave]
    split
    · simpa using hz
    split
    · linarith only [hf]
    split
    · linarith only [hs,ha]
    · simpa using hz
  by_cases hi : i = 1
  · simpa [position,Transmission.layered,Pi.single_apply,hi] using he
  · simpa [position,Transmission.layered,Pi.single_apply,hi,Ne.symm hi] using hz

theorem total_error (b : Branch) {N : ℕ} (hn : 0 < N) :
    |totalHeat b (wave (contactP b) (interp N)) - totalHeat b (response (contactP b))| ≤
    radius N 52 := by
  obtain ⟨a,b',c,d⟩ := grid_heats (in_range b) hn (t := 1) (by norm_num)
  unfold totalHeat response radius
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b',abs_le.mp c,abs_le.mp d]

theorem sampled_solution (b : Branch) {N : ℕ} (hn : 0 < N) :
    let p := contactP b
    let s := wave p (interp N)
    Model p s ∧ Starts (interp N) s ∧
    (∀ u, Model p u → Starts (interp N) u → Same u s) ∧
    (∀ z, Covers b z → axialChange b z + totalStored s 1 - totalStored s 0 +
      totalHeat b s = axialSupply) ∧
    |totalHeat b s - totalHeat b (response p)| ≤ radius N 52 := by
  obtain ⟨h,i,hu⟩ := determined (in_range b) (interp_smooth N) (interp_support hn)
  exact ⟨h,i,hu,fun _ hz => five_balance b h hz,total_error b hn⟩

theorem common_energy (b : Branch) :
    let p := contactP b
    ∃ z, Covers b z ∧ axialChange b z + totalStored (response p) 1 - 256/315 +
      totalHeat b (response p) = axialSupply := by
  obtain ⟨z,hz⟩ := covered b
  exact ⟨z,hz,by rw [← initial_energy (contactP b)]
                 exact five_balance b (solve_wave (in_range b) pulse_smooth pulse_support).1 hz⟩

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.five_balance
#print axioms Kasumi.Antiplane.position_error
#print axioms Kasumi.Antiplane.total_error
#print axioms Kasumi.Antiplane.sampled_solution
#print axioms Kasumi.Antiplane.common_energy
