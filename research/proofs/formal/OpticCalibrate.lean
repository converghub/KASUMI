import OpticScreen

/-! Sound and complete scan under the conservative raw-to-power conversion. Rejection concerns this conversion only. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}

theorem candidates (i k : ℕ) :
    i∈List.range' (I.n+2) (k+1-(I.n+2)) ↔ I.n+2≤ i ∧ i≤k := by
  rw [List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨_,_,_⟩;omega
  intro h
  exact ⟨i-(I.n+2),by omega,by omega⟩

theorem scan_exact (hv : valid I R₀=true) (hd : 0≤δ) (hu : δ≤1) (he : 0≤η) :
    (scan I R₀ (picked I R₀ hv) δ η).isSome=true ↔
      supported (domain I (of_decide_eq_true hv).1) (I.n+2) δ η I.time R₀ := by
  simp only [scan,List.find?_isSome,candidates,finite_iff I R₀ hv hd hu he,and_assoc]

theorem witness (hv : valid I R₀=true) (hd : 0≤δ) (hu : δ≤1) (he : 0≤η)
    (hc : scan I R₀ (picked I R₀ hv) δ η=some i) :
    I.n+2≤ i ∧ i≤picked I R₀ hv ∧
    oneRadius (domain I (of_decide_eq_true hv).1) (I.n+2) i 0
      ((η:ℝ)+drift i (δ:ℝ)) I.time≤(R₀:ℝ) := by
  have ha := (candidates I i _).mp (List.mem_of_find?_eq_some hc)
  exact ⟨ha.1,ha.2,(qualifies_iff I R₀ _ hd hu he i).mp (List.find?_some hc)⟩

def approved (k j : ℕ) := (scan I R₀ k (quantum j) 0).isSome

theorem approved_iff (hv : valid I R₀=true) {hi : I.ok=true}
    (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v) (j : ℕ) :
    approved I R₀ (picked I R₀ hv) j=true ↔
      ∃ i, I.n+2≤ i ∧ drift i (quantum j:ℝ)≤allowance (I.n+2) i (percent (domain I hi) v) := by
  have hq := (quantum_pos j).le
  have hu : quantum j≤1 := by simpa [quantum] using finer (Nat.zero_le j)
  rw [approved,scan_exact I R₀ hv hq hu le_rfl,supported,h.target]
  simp only [Rat.cast_zero,zero_add]
  exact exists_congr fun i => and_congr_right fun hii => pure_power h.order hii
    (drift_nonneg _ (Rat.cast_nonneg.mpr hq) (by exact_mod_cast hu))
    h.time ⟨h.left.le,h.right.le⟩ h.right

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.candidates
#print axioms Kasumi.Buried.Moment.Higher.Optic.scan_exact
#print axioms Kasumi.Buried.Moment.Higher.Optic.witness
#print axioms Kasumi.Buried.Moment.Higher.Optic.approved_iff
