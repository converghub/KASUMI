import HigherRead

/-! The exact uniform shock-heat radius for arbitrary simultaneous solid noise sets, including an unbounded number of instruments. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

open Kasumi.PressureScan Kasumi.BuriedFV
variable {τ m : ι → ℝ} {r t : ℝ} {H : List ℝ} {d : History a (N-1)}
variable (D₀ : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def cost (a : Range) (N : ℕ) (F : ι → Jet) (U : Set (ι → ℝ)) (t : ℝ) :=
  32*t*splitRate (chart a (radiusPoint a N F U)) N

def honest (a : Range) (N : ℕ) (F : ι → Jet) (τ : ι → ℝ) (U : Set (ι → ℝ)) (t r : ℝ)
    (E : History a (N-1) → (ι → ℝ) → ℝ) :=
  ∀ T : Train a, ∀ d m, record D₀ g y₀ α L hL N F τ U T d m →
    |readShock D₀ g y₀ α L hL T t-E d m| ≤ r

def central (N : ℕ) (F : ι → Jet) (τ : ι → ℝ) (U : Set (ι → ℝ)) (t : ℝ)
    (d : History a (N-1)) (m : ι → ℝ) :=
  centerVal {z | ∃ T, record D₀ g y₀ α L hL N F τ U T d m ∧ z=readShock D₀ g y₀ α L hL T t}

variable (ha : a.lo<a.hi) (hn : 2≤N) (h : ∀ i, Probe a N (F i)) (P : Noise U)
    (ht : ∀ i, 0≤τ i) (hg : t∈Icc 0 (window a))
include ha hn h P ht hg

theorem sufficient (hr : cost a N F U t≤r) :
    honest D₀ g y₀ α L hL a N F τ U t r (central D₀ g y₀ α L hL N F τ U t) := by
  intro T d m hT
  unfold central
  refine center_inside ⟨T,hT,rfl⟩ ?_
  rintro _ ⟨S,hS,rfl⟩
  have hp := (indistinguishable D₀ g y₀ α L hL hn P ht).mpr ⟨d,m,hS,hT⟩
  have hb := (heat_envelope h hn P ha).2 ⟨S,T,hp,rfl⟩
  rw [gap_formula _ _ _ _ _ _ _ hn hg hp.1.matches',abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤64) hg.1)]
  unfold cost at hr
  linarith only [hr,mul_le_mul_of_nonneg_left hb hg.1]

theorem minimax :
    (∃ E, honest D₀ g y₀ α L hL a N F τ U t r E) ↔ cost a N F U t≤r := by
  refine ⟨?_,fun h' => ⟨_,sufficient D₀ g y₀ α L hL ha hn h P ht hg h'⟩⟩
  rintro ⟨E,hE⟩
  obtain ⟨S,T,hp,he⟩ := example_at_limit h hn P
  obtain ⟨d,m,hS,hT⟩ := (indistinguishable D₀ g y₀ α L hL hn P ht).mp hp
  have hh := gap_formula D₀ g y₀ α L hL t hn hg hp.1.matches'
  rw [←pole_diff,he,arc,pole_value hn] at hh
  unfold cost
  linarith only [hh,(abs_le.mp (hE _ _ _ hS)).2,(abs_le.mp (hE _ _ _ hT)).1]

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.sufficient
#print axioms Kasumi.Buried.Moment.Higher.minimax
