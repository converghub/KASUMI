import OpticResolve

/-! Minimum precision refers to a symmetric error budget of two to the negative bit count. No quantizer model is assumed. -/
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

def quantum (j : ℕ) : ℚ := (1/2)^j
def goes (i : ℕ) (ε : ℚ) : Bool :=
  match ask I R₀ i 0 ε with
  | some (_,_,c) => c != .gt
  | none => false

theorem quantum_pos (j : ℕ) : 0<quantum j := by unfold quantum;positivity

theorem finer (h : i≤j) : quantum j≤quantum i :=
  pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/2) (by norm_num) h

theorem fine {u : ℝ} (hu : 0<u) : ∃ j, (quantum j:ℝ)≤u := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (1:ℝ)/2<1)
  exact ⟨j,by simpa [quantum] using hj.le⟩

theorem goes_radius (hi : I.ok=true) (i : ℕ) (he : 0≤η) :
    goes I R₀ i η=true ↔ oneRadius (domain I hi) (I.n+2) i 0 η I.time≤(R₀:ℝ) := by
  obtain ⟨p,z,c,hc⟩ := ready_ask I R₀ hi i le_rfl he
  have hh := ask_rel I R₀ hi _ le_rfl he hc
  rw [Rat.cast_zero] at hh
  simp [goes,hc,Transfer.rel_le hh]

variable {I R₀}
theorem goes_allow {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hi' : I.n+2≤ i) (he : 0≤η) :
    goes I R₀ i η=true ↔ (η:ℝ)≤allowance (I.n+2) i (percent (domain I hi) v) := by
  rw [goes_radius I R₀ hi i he,h.target,pure_power h.order hi'
    (Rat.cast_nonneg.mpr he) h.time ⟨h.left.le,h.right.le⟩ h.right]

theorem precision {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hi' : I.n+2≤ i) :
    ∃ j, ∀ l, goes I R₀ i (quantum l)=true ↔ j≤l := by
  let a := domain I hi
  have hx := (relative_width h.left h.right).1
  have hp : 0<allowance (I.n+2) i (percent a v) := by
    exact div_pos (seen (by omega) hi' hx) (by positivity)
  have hu : ∃ l, goes I R₀ i (quantum l)=true := by
    obtain ⟨l,hl⟩ := fine hp
    exact ⟨l,(goes_allow h hi' (quantum_pos l).le).mpr hl⟩
  refine ⟨Nat.find hu,fun l => ⟨Nat.find_min' hu,fun hl => ?_⟩⟩
  exact (goes_allow h hi' (quantum_pos l).le).mpr ((Rat.cast_le.mpr (finer hl)).trans
    ((goes_allow h hi' (quantum_pos _).le).mp (Nat.find_spec hu)))

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.quantum_pos
#print axioms Kasumi.Buried.Moment.Higher.Optic.finer
#print axioms Kasumi.Buried.Moment.Higher.Optic.fine
#print axioms Kasumi.Buried.Moment.Higher.Optic.goes_radius
#print axioms Kasumi.Buried.Moment.Higher.Optic.goes_allow
#print axioms Kasumi.Buried.Moment.Higher.Optic.precision
