import OpticRaw

/-! For pressure noise increasing the degree also increases the conversion cost. It suffices to examine the prefix ending at the optimum for direct readout. -/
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

def supported (a : Range) (N : ℕ) (d e t r : ℝ) :=
  ∃ i, N≤ i ∧ oneRadius a N i 0 (e+drift i d) t≤r

def qualifies (δ ε : ℚ) (i : ℕ) : Bool := goes I R₀ i (ε+drift i δ)

def scan (i : ℕ) (δ ε : ℚ) :=
  (List.range' (I.n+2) (i+1-(I.n+2))).find? (qualifies I R₀ δ ε)

theorem finite (hn : 2≤N) (hx : a.lo<v) (hy : v<a.hi) (h : First N (percent a v) k)
    (hd : 0≤d) (hu : d≤1) (he : 0≤e) (ht : 0<t) :
    supported a N d e t (rateGoal a N t v) ↔
    ∃ i, N≤ i ∧ i≤k ∧ oneRadius a N i 0 (e+drift i d) t≤rateGoal a N t v := by
  refine ⟨fun ⟨i,hi,hh⟩ => ?_,fun ⟨i,hi,_,hh⟩ => ⟨i,hi,hh⟩⟩
  rcases le_total i k with ha|ha
  · exact ⟨i,hi,ha,hh⟩
  refine ⟨k,h.start,le_rfl,(pure_power hn h.start (add_nonneg he (drift_nonneg _ hd hu))
    ht ⟨hx.le,hy.le⟩ hy).mpr ?_⟩
  exact (add_le_add_left (grows ha hd hu) e).trans (necessary hn hx hy h le_rfl
    (add_nonneg he (drift_nonneg _ hd hu)) ht hh)

theorem qualifies_iff (hi : I.ok=true) (hd : 0≤δ) (hu : δ≤1) (he : 0≤η) (i : ℕ) :
    qualifies I R₀ δ η i=true ↔
    oneRadius (domain I hi) (I.n+2) i 0 ((η:ℝ)+drift i (δ:ℝ)) I.time≤(R₀:ℝ) := by
  have hp : 0≤η+drift i δ := add_nonneg he (sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hd)))
  rw [qualifies,goes_radius I R₀ hi i hp]
  simp only [Rat.cast_add,drift,
    Rat.cast_sub,Rat.cast_one,Rat.cast_pow]

theorem finite_iff (hv : valid I R₀=true) (hd : 0≤δ) (hu : δ≤1) (he : 0≤η) :
    supported (domain I (of_decide_eq_true hv).1) (I.n+2) δ η I.time R₀ ↔
    ∃ i, I.n+2≤ i ∧ i≤picked I R₀ hv ∧ qualifies I R₀ δ η i=true := by
  obtain ⟨v,h⟩ := applies I R₀ hv
  have hc := choice h (reachable I R₀ hv)
  have hf := finite h.order h.left h.right hc (Rat.cast_nonneg.mpr hd)
    (by exact_mod_cast hu : (δ:ℝ)≤1) (Rat.cast_nonneg.mpr he) h.time
  rw [←h.target] at hf
  simp only [qualifies_iff I R₀ (of_decide_eq_true hv).1 hd hu he]
  exact hf

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.finite
#print axioms Kasumi.Buried.Moment.Higher.Optic.qualifies_iff
#print axioms Kasumi.Buried.Moment.Higher.Optic.finite_iff
