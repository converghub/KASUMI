import PencilBound

/-! Exact criterion for an arbitrary prior based on the first K statistics, at every noise level. The estimator does not need to know the prior. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {U : Train a → Prop} {t s ε r : ℝ}

open SlipShock (I)
open Balanced

variable (D₀ : ℝ) (w : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0≤L i)

variable (hn : 2≤N) (hk : K<N) (hu : known K U) (ht : t∈Icc 0 (window a)) (hs : 0≤s)
include hn hk hu ht hs

theorem sharp (hr : 0≤r) :
    (∃ E, reliable D₀ w y α L hL t a s ε N U r E) ↔ passes N K U s ε t r := by
  constructor
  · rintro ⟨E,hE⟩ S T hp hS _ he
    have hT := hu (A:=S) (B:=T) (fun i hi => hp.matches' i (by omega)) hS
    have hh := (observation_iff D₀ w y α L hL (by omega : 1≤N-1)).mpr hp.matches'
    have hm := gap_scan_abs D₀ w y α hs hp.matches' (by omega : 0<N)
    obtain ⟨hx,hz⟩ := midpoint_observation (hm.trans_le (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ)≤2)))
    have h₁ := hE S hp.left hS _ hx
    have h₂ := hE T hp.right hT _ hz
    rw [hh] at h₁
    have h₃ := gap_formula D₀ w y α L hL t hn ht hp.matches'
    linarith only [h₃,(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  intro h
  refine ⟨bandRule D₀ w y α L hL t s ε N,?_⟩
  intro T hT hT' z hz
  unfold bandRule
  refine center_inside ⟨T,hT,rfl,hz,rfl⟩ ?_
  rintro _ ⟨S,hS,he,hx,rfl⟩
  have hq := (observation_iff D₀ w y α L hL (by omega : 1≤N-1)).mp he
  have hp : Pair N S T := ⟨hS,hT,hq⟩
  have hv := (gap_scan_abs D₀ w y α hs hq (by omega : 0<N)).symm.trans_le (overlapping hx hz)
  have hw := absolute_bound hn hk hu hr ht.1 h hp hT' (by linarith only [hv])
  rw [gap_formula _ _ _ _ _ _ _ hn ht hq,abs_mul,abs_of_nonneg
    (mul_nonneg (by norm_num : (0:ℝ)≤64) ht.1)]
  linarith only [hw]

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.sharp
