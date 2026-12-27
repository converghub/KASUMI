import ConditionThreshold

/-! The exact threshold decision is for the existence of a single real-valued six-component estimator on all compatible solutions, even at a binding rational threshold. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def enquire (hr : compute o P grid η=some r) (hy : r.finding.yes=true) (R : ℚ) :=
  compareRisk o P R r.count (admitted hr hy)

def Attain (M : Train a → Prop) (H : List ℝ) (K : ℝ) :=
  ∃ E, ∀ A, M A → Within K (exactTerms D α L hL g y₀ A H) E

structure Classification (F : ℝ → Prop) (R : ℝ) (d : Ordering) : Prop where
  below : d=.lt ↔ ∃ K<R, F K
  equal : d=.eq ↔ F R ∧ ¬∃ K<R, F K
  above : d=.gt ↔ ¬F R

theorem order_facts {F : ℝ → Prop} {d : Ordering} (h : ∀ z, F z ↔ x≤z) (he : Says x y d) :
    Classification F y d := by
  have hh : (∃ z<y, F z) ↔ x<y :=
    ⟨fun ⟨z,hz,ha⟩ => ((h z).mp ha).trans_lt hz,fun hy => ⟨x,hy,(h x).mpr le_rfl⟩⟩
  constructor
  · rw [hh]
    cases d <;> simp only [Says] at he
    · simp [he]
    · simp [he]
    simp [not_lt.mpr he.le]
  · rw [hh,h y,not_lt,le_antisymm_iff.symm]
    cases d <;> simp only [Says] at he
    · simp [he.ne]
    · simp [he]
    simp [he.ne']
  rw [h y,not_le]
  cases d <;> simp only [Says] at he
  · simp [not_lt.mpr he.le]
  · simp [he]
  simp [he]

theorem direct_targets (hr : compute o P grid η=some r) (hy : r.finding.yes=true) :
    ∃ a, Basis o a ∧ Okay a P ∧
    Guarantee D g y₀ α L hL o grid η r (Measured (a:=a) D g y₀ α o P) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (Measured (a:=a) D g y₀ α o P)
        (qSteps (course o grid))) R (enquire hr hy R).outcome := by
  obtain ⟨a,h,hp,hg⟩ := total D g y₀ α L hL hr
  obtain ⟨A,ha⟩ := hg.consistent.mp hy
  obtain ⟨l,u,he⟩ := has_ends D g y₀ α h hp ha
  have ht := allowed_time hg.schedule
  rw [hg.time] at ht
  refine ⟨a,h,hp,hg,fun R => ?_⟩
  have hh := optimal D g y₀ α L hL h he hg.schedule
  rw [hg.time] at hh
  exact order_facts hh (compareRisk_sound h he ht.1 (admitted hr hy) r.count R)

theorem prefix_targets (hr : compute (plain o) P grid η=some r) (hy : r.finding.yes=true) :
    ∃ a, Basis o a ∧ Okay a P ∧
    Guarantee D g y₀ α L hL o grid η r (MeasuredPrefix (a:=a) D g y₀ α o P) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (MeasuredPrefix (a:=a) D g y₀ α o P)
        (qSteps (course o grid))) R (enquire hr hy R).outcome := by
  obtain ⟨a,h,hp,hh,hq⟩ := direct_targets D g y₀ α L hL hr hy
  have hv : Basis o a := ⟨h.model,h.length,h.sample,h.count⟩
  have hm : Measured (a:=a) D g y₀ α (plain o) P=MeasuredPrefix D g y₀ α o P :=
    funext fun _ => propext (unrestricted D g y₀ α hv)
  rw [hm] at hh hq
  exact ⟨a,hv,hp,⟨hh.range,hh.schedule,hh.time,hh.consistent,hh.witness,hh.closure,hh.bound,hh.excess⟩,hq⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.order_facts
#print axioms Kasumi.Condition.direct_targets
#print axioms Kasumi.Condition.prefix_targets
