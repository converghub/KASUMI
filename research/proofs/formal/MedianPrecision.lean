import MedianCast
import MedianOptimum

/-! Every positive rational budget has a least passing dyadic exponent. This decision compares the target with the global nonlinear risk. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def accepts (δ ε : ℚ) := decide (0≤δ ∧ radius δ≤ε)

theorem accepts_exact (δ ε : ℚ) : accepts δ ε=true ↔ 0≤(δ:ℝ) ∧ radius (δ:ℝ)≤(ε:ℝ) := by
  rw [accepts,decide_eq_true_eq,←cost_cast,Rat.cast_nonneg,Rat.cast_le]

theorem decision (hd : 0≤δ) :
    (accepts δ ε=true ↔ ∃ F, RawSafe δ ε F) ∧
    (accepts δ ε=true ↔ ∃ F, MedianSafe δ ε F) := by
  have hv := (Rat.cast_nonneg (K:=ℝ)).mpr hd
  rw [raw_exact hv,median_exact hv,accepts_exact,and_iff_right hv]
  exact ⟨Iff.rfl,Iff.rfl⟩

def passes (ε : ℚ) (j : ℕ) := accepts (quantum j) ε

theorem small_passes (he : 0<ε) : ∃ j, passes ε j=true := by
  obtain ⟨j,hj⟩ := fine (lt_min ((Rat.cast_pos (K:=ℝ)).mpr he) (by norm_num : (0:ℝ)<1/4))
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hj
  have hd := ((Rat.cast_pos (K:=ℝ)).mpr (quantum_pos j)).le
  refine ⟨j,(accepts_exact ..).mpr ⟨hd,?_⟩⟩
  rw [cost_narrow h₂]
  linarith only [h₁,hd,sq_nonneg (quantum j:ℝ)]

theorem finer_passes (hi : passes ε i=true) (hij : i≤j) : passes ε j=true := by
  have hv := (accepts_exact ..).mp hi
  exact (accepts_exact ..).mpr ⟨Rat.cast_nonneg.mpr (quantum_pos j).le,
    (cost_mono (Rat.cast_le.mpr (finer hij))).trans hv.2⟩

theorem eventual (he : 0<ε) : ∃ i, ∀ j, passes ε j=true ↔ i≤j := by
  have h := small_passes he
  exact ⟨Nat.find h,fun _ => ⟨Nat.find_min' h,finer_passes (Nat.find_spec h)⟩⟩

def exponent (ε : ℚ) (he : 0<ε) := minimal (passes ε) (stop (eventual he))

theorem exponent_exact (he : 0<ε) (j : ℕ) :
    accepts (quantum j) ε=true ↔ exponent ε he≤j :=
  minimum (eventual he) (stop (eventual he)) j

theorem chosen (he : 0<ε) : accepts (quantum (exponent ε he)) ε=true :=
  (exponent_exact he _).mpr le_rfl

theorem globally_minimal (he : 0<ε) (j : ℕ) :
    ((∃ F, RawSafe (quantum j) ε F) ↔ exponent ε he≤j) ∧
    ((∃ F, MedianSafe (quantum j) ε F) ↔ exponent ε he≤j) := by
  obtain ⟨hf,hg⟩ := decision (ε:=ε) (quantum_pos j).le
  exact ⟨hf.symm.trans (exponent_exact he j),hg.symm.trans (exponent_exact he j)⟩

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.accepts_exact
#print axioms Kasumi.Buried.Moment.Higher.Median.decision
#print axioms Kasumi.Buried.Moment.Higher.Median.small_passes
#print axioms Kasumi.Buried.Moment.Higher.Median.finer_passes
#print axioms Kasumi.Buried.Moment.Higher.Median.eventual
#print axioms Kasumi.Buried.Moment.Higher.Median.exponent_exact
#print axioms Kasumi.Buried.Moment.Higher.Median.chosen
#print axioms Kasumi.Buried.Moment.Higher.Median.globally_minimal
