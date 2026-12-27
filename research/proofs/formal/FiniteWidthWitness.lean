import FiniteWidthPrecision

/-! A failed test on an eligible subinterval can rule out every coarser precision even for designs outside the explicit formula. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {δ : ℚ} {a : Range}

/-- The scalar moment allowance for the six-output sufficient condition. -/
def CanRead (n m : ℕ) (x d : ℝ) :=
  ∃ p, Lobe.admissible n p ∧ Noisy n m d (fun _ => 0) p (m*allowance (n+1) (n+1) x)

theorem can_read_iff (hm : 0<m) :
    CanRead n m x d ↔ Offered n d (allowance (n+1) (n+1) x) := by
  exact ⟨by rintro ⟨p,hp,h⟩;exact ⟨_,hp,(cost_iff hp hm).mp h⟩,
    by rintro ⟨p,hp,h⟩;exact ⟨_,hp,(cost_iff hp hm).mpr h⟩⟩

theorem narrower_wins (hm : 0<m) (h : CanRead n m x d) (he : v≤d) :
    CanRead n m x v := by
  obtain ⟨p,hp,hb⟩ := (can_read_iff hm).mp h
  exact (can_read_iff hm).mpr ⟨_,hp,budget_down hb he⟩

theorem passes_iff {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hm : 0<m) :
    passes I R₀ δ=true ↔ eligibleQ (I.n+1) δ=true ∧
      CanRead (I.n+1) m (percent (domain I hi) v) (δ:ℝ) := by
  rw [exact_test I R₀ h,check_exact (by omega),can_read_iff hm]
  apply and_congr_right
  intro hd
  exact ⟨fun hu => ⟨_,design_monic (by omega) hd.1,
    budget_up ((designed_iff (by omega) hd.1).mpr hd) hu⟩,
    fun hu => floor_bound (by omega) hd.1 hu⟩

def witness (n : ℕ) (j : ℕ) : ℚ :=
  let d := quantum (j-1)
  if eligibleQ n d then d else min d (1/((n:ℚ)^2+1))

def strong (hv : valid I R₀=true) : Bool :=
  let j := exponent I R₀ hv
  j==0 || !(passes I R₀ (witness (I.n+1) j))

theorem witness_eligible (hn : 1≤n) (j : ℕ) : eligibleQ n (witness n j)=true := by
  rw [witness]
  split
  · assumption
  rw [check_exact hn]
  refine basic_width hn (Rat.cast_pos.mpr (lt_min (quantum_pos _) (by positivity))) ?_
  simp

theorem witness_le (h : i<j) (n : ℕ) : witness n j≤quantum i := by
  apply le_trans _ (finer (show i≤j-1 by omega))
  rw [witness]
  split
  · exact le_rfl
  exact min_le_left _ _

theorem globally_minimal {hi : I.ok=true}
    (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hm : 0<m) (hv : valid I R₀=true) (hs : strong I R₀ hv=true) (j : ℕ) :
    CanRead (I.n+1) m (percent (domain I hi) v) (quantum j) ↔ exponent I R₀ hv≤j := by
  constructor
  · intro hc
    by_contra! hh
    have hu := narrower_wins hm hc (Rat.cast_le.mpr (witness_le hh (I.n+1)))
    have hb := (passes_iff I R₀ h hm).mpr ⟨witness_eligible (by omega) _,hu⟩
    have h₀ : exponent I R₀ hv≠0 := by omega
    simp [strong,hb,h₀] at hs
  exact fun he => ((passes_iff I R₀ h hm).mp ((exponent_exact I R₀ hv j).mpr he)).2

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.can_read_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.narrower_wins
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.passes_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.witness_eligible
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.witness_le
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.globally_minimal
