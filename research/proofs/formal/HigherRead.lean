import HigherChoice

/-! The shifted responses are calibrated gas pressure integrals at independent times. History retains the first N−1 powers exactly. -/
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

def instrument (D : Jet) (T : Train a) (t : ℝ) :=
  read D₀ g y₀ α T t (Sparse.channel (D 0))/(2*lag a t)
def sample (F : ι → Jet) (T : Train a) (τ : ι → ℝ) : ι → ℝ :=
  fun i => instrument D₀ g y₀ α (F i) T (τ i)
def record (N : ℕ) (F : ι → Jet) (τ : ι → ℝ) (U : Set (ι → ℝ)) (T : Train a)
    (d : History a (N-1)) (m : ι → ℝ) :=
  T.points.length=N ∧ history D₀ g y₀ α L hL T (N-1)=d ∧ sample D₀ g y₀ α F T τ-m∈U

theorem physical (F : ι → Jet) (T : Train a) (ht : ∀ i, 0≤τ i) :
    sample D₀ g y₀ α F T τ=signal F T := by
  funext i
  rw [sample,instrument,Sparse.moment_read,mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (lag_pos a (ht i)).ne')]
  rfl

variable (hn : 2≤N) (P : Noise U) (ht : ∀ i, 0≤τ i)
include hn P ht

theorem indistinguishable : compatible N F U S T ↔
    ∃ d m, record D₀ g y₀ α L hL N F τ U S d m ∧ record D₀ g y₀ α L hL N F τ U T d m := by
  have ho := observation_iff D₀ g y₀ α L hL (S:=S) (T:=T) (by omega : 1≤N-1)
  constructor
  · rintro ⟨hp,hh⟩
    obtain ⟨m,hs,hu⟩ := common P hh
    rw [←physical D₀ g y₀ α _ S ht] at hs
    rw [←physical D₀ g y₀ α _ T ht] at hu
    exact ⟨_,m,⟨hp.left,ho.mpr hp.matches',hs⟩,hp.right,rfl,hu⟩
  rintro ⟨d,m,⟨hs,hd,hv⟩,ht',he,hw⟩
  rw [physical D₀ g y₀ α _ S ht] at hv
  rw [physical D₀ g y₀ α _ T ht] at hw
  exact ⟨⟨hs,ht',ho.mp (hd.trans he.symm)⟩,shared P hv hw⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.physical
#print axioms Kasumi.Buried.Moment.Higher.indistinguishable
