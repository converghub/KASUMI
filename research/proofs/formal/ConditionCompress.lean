import ConditionSelect
import ConditionTwo

/-! Executable data-dependent compression. Replacing all readings by the returned list leaves the set of physical realizations exactly unchanged, including when it is empty. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def compress (o : PressureScan.Data) (P : List Device) : List Device :=
  if hi : 0≤(limitsQ o).1 then
    let arr := bank o.n (newtonRow o) (peak P)
    carriers (matrices o) (limitsQ o) hi (encode o.n arr) P
  else []

theorem lower_nonneg (h : Basis o a) : 0≤(limitsQ o).1 := by
  have ht : (0:ℝ)≤(Cut.br (limitsQ o)).1 := by
    rw [limits_cast o h.model]
    exact (floor_pos a o.n).le.trans (le_max_left _ _)
  simpa [Cut.br] using ht

theorem compressed (o : PressureScan.Data) (P : List Device) :
    (compress o P).length≤2 ∧ compress o P⊆P := by
  rw [compress]
  split
  · exact ⟨carrier_size _ _ _ _ _,carrier_membership _ _ _ _ _⟩
  simp

theorem same_readings (h : Basis o a) (hp : Okay a P) :
    Measured D g y₀ α o P A ↔ Measured D g y₀ α o (compress o P) A := by
  rw [Measured,Measured]
  refine and_congr_right fun hs => ?_
  constructor
  · exact fun hh f hf => hh f ((compressed o P).2 hf)
  intro hh
  have hv := pinned_of_fits D g y₀ α h hs
  have ht := (legal_iff D g y₀ α h [] _).mpr ⟨A,⟨hs,by simp⟩,rfl⟩
  have hw := oriented h hp
  rw [as_list] at hw
  have ho := carrier_support (matrices o) (limitsQ o) (lower_nonneg h)
    (encoded o P) hw (Buried.product A)
  apply (readings hv P).mp
  rw [as_list]
  have hh' : ∀ b∈(compress o P).map (encoded o P), Holds b (Buried.product A) := by
    rw [List.forall_mem_map]
    exact fun f hf => (signal_exact hv ((compressed o P).2 hf)).mpr (hh f hf)
  rw [compress,dif_pos (lower_nonneg h)] at hh'
  exact ((ho.mpr ⟨ht.1,ht.2.1,hh'⟩).2.2)

theorem same_prefix_readings (h : Basis o a) (hp : Okay a P) :
    MeasuredPrefix D g y₀ α o P A ↔ MeasuredPrefix D g y₀ α o (compress (plain o) P) A := by
  rw [←unrestricted D g y₀ α h,←unrestricted D g y₀ α h]
  exact same_readings D g y₀ α (plain_basis h) hp

def pickDevices (o : PressureScan.Data) (P : List Device) (grid : List ℚ) (η : ℚ) :=
  if prepare o P grid η then some (compress o P) else none

theorem picked_data {Z : List Device} (hz : pickDevices o P grid η=some Z) :
    Z.length≤2 ∧ Z⊆P ∧ ∃ a, Basis o a ∧ Okay a P ∧ Okay a Z ∧
    ∀ A : Train a, Measured D g y₀ α o P A ↔ Measured D g y₀ α o Z A := by
  rw [pickDevices] at hz
  split at hz
  · rename_i ht
    obtain rfl := Option.some.inj hz
    obtain ⟨a,h⟩ := enabled ht
    obtain ⟨hl,hm⟩ := compressed o P
    exact ⟨hl,hm,a,h.base,h.sensors,fun _ hf => h.sensors _ (hm hf),
      fun _ => same_readings D g y₀ α h.base h.sensors⟩
  cases hz

theorem picked_prefix {Z : List Device} (hz : pickDevices (plain o) P grid η=some Z) :
    Z.length≤2 ∧ Z⊆P ∧ ∃ a, Basis o a ∧ Okay a P ∧ Okay a Z ∧
    ∀ A : Train a, MeasuredPrefix D g y₀ α o P A ↔ MeasuredPrefix D g y₀ α o Z A := by
  rw [pickDevices] at hz
  split at hz
  · rename_i ht
    obtain rfl := Option.some.inj hz
    obtain ⟨a,h⟩ := enabled ht
    have hv : Basis o a := ⟨h.base.model,h.base.length,h.base.sample,h.base.count⟩
    obtain ⟨hl,hm⟩ := compressed (plain o) P
    exact ⟨hl,hm,a,hv,h.sensors,fun _ hf => h.sensors _ (hm hf),
      fun _ => same_prefix_readings D g y₀ α hv h.sensors⟩
  cases hz

end Kasumi.Condition
#print axioms Kasumi.Condition.lower_nonneg
#print axioms Kasumi.Condition.compressed
#print axioms Kasumi.Condition.same_readings
#print axioms Kasumi.Condition.same_prefix_readings
#print axioms Kasumi.Condition.picked_data
#print axioms Kasumi.Condition.picked_prefix
