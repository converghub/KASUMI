import BalancedCap

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

open SlipShock (I)
variable (D₀ : ℝ) (u : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0≤L i)
    (t : ℝ) {s ε K : ℝ} {P : Train a → Prop}

def reliable (a : Range) (s ε : ℝ) (N : ℕ) (P : Train a → Prop) (K : ℝ)
    (E : History a (N-1) → ℝ → ℝ) :=
  ∀ S : Train a, S.points.length=N → P S → ∀ z : ℝ, |scan D₀ u y α S s N-z| ≤ ε →
    |readShock D₀ u y α L hL S t-E (history D₀ u y α L hL S (N-1)) z| ≤ K

def bestFor (a b : Range) (s ε : ℝ) (N : ℕ) (P : Train a → Prop) (K : ℝ) :=
  (∃ E, reliable D₀ u y α L hL t a s ε N P K E) ↔ worstRadius b N t≤K

variable (hn : 2≤N) (ht : t∈Icc 0 (window a))
include hn ht

theorem restrict_upper (hu : ∀ {S T : Train a}, Pair N S T → P T →
    |inverse S-inverse T|≤splitRate b N) :
    reliable D₀ u y α L hL t a s ε N P (worstRadius b N t) (bandRule D₀ u y α L hL t s ε N) := by
  intro T hT ht' z hz
  unfold bandRule
  refine center_inside ⟨T,hT,rfl,hz,rfl⟩ ?_
  rintro _ ⟨S,hS,he,_,rfl⟩
  have hh := (observation_iff D₀ u y α L hL (by omega : 1≤N-1)).mp he
  have hp : Pair N S T := ⟨hS,hT,hh⟩
  have hv := hu hp ht'
  have h₀ : 0≤64*t := mul_nonneg (by norm_num) ht.1
  rw [gap_formula _ _ _ _ _ _ _ hn ht hh,abs_mul,abs_of_nonneg h₀,worstRadius]
  linarith only [mul_le_mul_of_nonneg_left hv h₀]

theorem sharp_risk (h₀ : 0≤s) (hl : a.lo≤b.lo) (hh : b.hi≤a.hi)
    (hc : saturation a s b N≤ε)
    (hP : ∀ φ∈({0,Real.pi} : Set ℝ), P (rebase (ringTrain b N φ) a hl hh))
    (hu : ∀ {S T : Train a}, Pair N S T → P T →
      |inverse S-inverse T|≤splitRate b N) : bestFor D₀ u y α L hL t a b s ε N P K := by
  constructor
  · rintro ⟨E,hE⟩
    let A := rebase (ringTrain b N 0) a hl hh
    let B := rebase (ringTrain b N Real.pi) a hl hh
    have hp : Pair N A B := widen (pair_ring b hn) hl hh
    have h₁ := (observation_iff D₀ u y α L hL (by omega : 1≤N-1)).mpr hp.matches'
    have h₂ := gap_scan_abs D₀ u y α h₀ hp.matches' (by omega : 0<N)
    rw [show |lastGap N A B|=amplitude b N from last_ring (by omega)] at h₂
    obtain ⟨hx,hz⟩ := midpoint_observation
      (h₂.trans_le (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤2)))
    have he := hE A hp.left (hP 0 (by simp)) _ hx
    rw [h₁] at he
    have hg := gap_formula D₀ u y α L hL t hn ht hp.matches'
    rw [show inverse A-inverse B=splitRate b N from separated_sums b N (by omega)] at hg
    unfold worstRadius
    linarith only [hg,(abs_le.mp he).2,(abs_le.mp (hE B hp.right (hP Real.pi (by simp)) _ hz)).1]
  intro hw
  exact ⟨bandRule D₀ u y α L hL t s ε N,fun _ hS hP z hz =>
    (restrict_upper D₀ u y α L hL t hn ht hu _ hS hP z hz).trans hw⟩

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.restrict_upper
#print axioms Kasumi.Buried.Moment.Balanced.sharp_risk
