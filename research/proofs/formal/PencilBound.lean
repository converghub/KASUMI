import PencilReduction

/-! Arbitrary restrictions determined by the first K moments. An absolute error test needs only signed tests over reduced support. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {U : Train a → Prop} {t s ε r : ℝ}

open SlipShock (I)
open Balanced

def known (K : ℕ) (U : Train a → Prop) := ∀ {A B : Train a}, Matches K A B → U A → U B

def passes (N K : ℕ) (U : Train a → Prop) (s ε t r : ℝ) :=
  ∀ S T : Train a, Pair N S T → U S → small (N+K) S T →
    lag a s*|lastGap N S T|≤ε →
    32*t*(inverse S-inverse T) ≤ r

theorem reduced (hn : 2≤N) (hk : K<N) (hu : known K U) (hr : 0≤r)
    (ht : 0≤t) (h : passes N K U s ε t r) (hp : Pair N S T) (hs : U S)
    (he : lag a s*|lastGap N S T|≤ε) : 32*t*(inverse S-inverse T) ≤ r := by
  by_cases hz : offset S T=0
  · rw [offset_zero hp hz,sub_self,mul_zero];exact hr
  obtain ⟨A,B,hq,hb,hg⟩ := simplify hn hp hz hk.le
  exact (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ)≤32*t)).trans
    (h A B hq.pair (hu hq.fixed hs) hb (by rw [←same_gap (by omega) hp hq];exact he))

theorem absolute_bound (hn : 2≤N) (hk : K<N) (hu : known K U) (hr : 0≤r)
    (ht : 0≤t) (h : passes N K U s ε t r) (hp : Pair N S T) (hx : U T)
    (he : lag a s*|lastGap N S T|≤ε) : 32*t*|inverse S-inverse T| ≤ r := by
  have hs := hu (A:=T) (B:=S) (fun i hi => (hp.matches' i (by omega)).symm) hx
  have h₁ := reduced hn hk hu hr ht h hp hs he
  rw [lastGap,abs_sub_comm] at he
  have h₂ := reduced hn hk hu hr ht h (swapped hp) hx he
  rcases le_total (inverse S) (inverse T) with hv|hv
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv)];exact h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hv)];exact h₁

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.reduced
#print axioms Kasumi.Buried.Moment.Pencil.absolute_bound
