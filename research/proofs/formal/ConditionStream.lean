import ConditionSubset
import ConditionTwo
import ConditionClass
import ConditionAnyOrigin

/-! Recover two original readings from a measurement record using only directed feasibility on opposing half-bands. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def thin (o : PressureScan.Data) (P : List Device) : List Device :=
  subsetTwo (matrices o) (limitsQ o) (corrected o P) P

theorem thinned (h : Basis o a) (hp : marked o P=true) :
    (thin o P).length≤2 ∧ thin o P⊆P := by
  have hw := directed_record h hp
  exact subset_two _ hw

theorem thin_readings (h : Basis o a) (hp : marked o P=true) :
    Measured D g y₀ α o P A ↔ Measured D g y₀ α o (thin o P) A := by
  rw [Measured,Measured]
  refine and_congr_right fun hs => ?_
  constructor
  · exact fun hh f hf => hh f ((thinned h hp).2 hf)
  intro hh
  have hv := pinned_of_fits D g y₀ α h hs
  have ht := (legal_iff D g y₀ α h [] _).mpr ⟨A,⟨hs,by simp⟩,rfl⟩
  have hw := directed_record h hp
  have ho := subset_exact (limitsQ o) hw (Buried.product A)
  have hh' : ∀ b∈(thin o P).map (corrected o P), Holds b (Buried.product A) := by
    rw [List.forall_mem_map]
    exact fun f hf => (corrected_exact ..).mpr ((signal_exact hv ((thinned h hp).2 hf)).mpr (hh f hf))
  have hu := ((ho.mpr ⟨ht.1,ht.2.1,hh'⟩).2.2)
  intro f hf
  exact (signal_exact hv hf).mp ((corrected_exact ..).mp (hu _ (List.mem_map_of_mem hf)))

theorem thin_prefix_readings (h : Basis o a) (hp : marked o P=true) :
    MeasuredPrefix D g y₀ α o P A ↔ MeasuredPrefix D g y₀ α o (thin (plain o) P) A := by
  rw [←unrestricted D g y₀ α h,←unrestricted D g y₀ α h]
  exact thin_readings D g y₀ α (plain_basis h) hp

def selectDevices (o : PressureScan.Data) (P : List Device) (grid : List ℚ) (η : ℚ) :=
  if prepare o [] grid η=true ∧ admissibleTime o P=true ∧ marked o P=true then some (thin o P) else none

theorem selected_data {Z : List Device} (hz : selectDevices o P grid η=some Z) :
    Z.length≤2 ∧ Z⊆P ∧ ∃ a, Basis o a ∧ admissibleTime o P=true ∧ marked o P=true ∧
    ∀ A : Train a, Measured D g y₀ α o P A ↔ Measured D g y₀ α o Z A := by
  rw [selectDevices] at hz
  split at hz
  · rename_i ht
    obtain rfl := Option.some.inj hz
    obtain ⟨a,h⟩ := enabled ht.1
    obtain ⟨hl,hm⟩ := thinned h.base ht.2.2
    exact ⟨hl,hm,a,h.base,ht.2.1,ht.2.2,
      fun _ => thin_readings D g y₀ α h.base ht.2.2⟩
  cases hz

theorem selected_prefix {Z : List Device} (hz : selectDevices (plain o) P grid η=some Z) :
    Z.length≤2 ∧ Z⊆P ∧ ∃ a, Basis o a ∧ admissibleTime o P=true ∧ marked o P=true ∧
    ∀ A : Train a, MeasuredPrefix D g y₀ α o P A ↔ MeasuredPrefix D g y₀ α o Z A := by
  rw [selectDevices] at hz
  split at hz
  · rename_i ht
    obtain rfl := Option.some.inj hz
    obtain ⟨a,h⟩ := enabled ht.1
    have hv : Basis o a := ⟨h.base.model,h.base.length,h.base.sample,h.base.count⟩
    obtain ⟨hl,hm⟩ := thinned h.base ht.2.2
    exact ⟨hl,hm,a,hv,ht.2.1,ht.2.2,
      fun _ => thin_prefix_readings D g y₀ α hv ht.2.2⟩
  cases hz

end Kasumi.Condition
#print axioms Kasumi.Condition.thinned
#print axioms Kasumi.Condition.thin_readings
#print axioms Kasumi.Condition.thin_prefix_readings
#print axioms Kasumi.Condition.selected_data
#print axioms Kasumi.Condition.selected_prefix
