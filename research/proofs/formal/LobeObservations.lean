import LobeOptimal

/-! Raw pressures are in the unit interval. Low moments need not be exact for the readout bound. Their uncertainty contributes a separate explicit term. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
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
open Polynomial.Chebyshev
variable {p q : ℝ[X]}
variable {U V : List ℝ} {F G : ℝ → ℝ} {H A E : ℕ → ℝ}

def measured (d : ℝ) (U V : List ℝ) :=
  List.Forall₂ (fun x y => x∈Icc (0:ℝ) 1 ∧ y∈Icc (0:ℝ) 1 ∧ |x-y|≤d) U V

theorem transmit (hd : measured d U V) (h : ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1, |x-y|≤d →
    |F x-G y|≤B) : |testSum U F-testSum V G|≤U.length*B := by
  unfold measured at hd
  induction hd with
  | nil => simp [testSum]
  | @cons x y U V h₀ _ ih =>
    change |(F x+testSum U F)-(G y+testSum V G)|≤_
    rw [show ∀ a b c d : ℝ, a+b-(c+d)=(a-c)+(b-d) by intros;ring,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*B)]
    exact (abs_add_le ..).trans (add_le_add (h x h₀.1 y h₀.2.1 h₀.2.2) ih)

theorem transmit_raw (k : ℕ) (hd : measured d U V) (hu : d≤1) :
    |powers U k-powers V k|≤U.length*drift k d :=
  transmit hd (fun _ hx _ hy h => raw_bound k hx hy h hu)

def lowerSum (n : ℕ) (p : ℝ[X]) (H : ℕ → ℝ) :=
  ∑ i∈Finset.range (n+1), p.coeff i*H i
def combine (n : ℕ) (p : ℝ[X]) (H : ℕ → ℝ) (V : List ℝ) :=
  testSum V (fun x => p.eval x)-lowerSum n p H
def surcharge (n : ℕ) (p : ℝ[X]) (E : ℕ → ℝ) :=
  ∑ i∈Finset.range (n+1), |p.coeff i| * E i

theorem recovers (hp : admissible n p) (U : List ℝ) :
    combine n p (powers U) U=powers U (n+1) := by
  rw [combine,Moment.eval_sum _ _ hp.1,Finset.sum_range_succ,hp.2,one_mul,lowerSum]
  ring

theorem spent (p : ℝ[X]) (he : ∀ i≤n, |H i-A i|≤E i) :
    |lowerSum n p H-lowerSum n p A|≤surcharge n p E := by
  rw [lowerSum,lowerSum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (he i (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

theorem accuracy (hp : admissible n p) (hg : gain p B) (hb : 0≤B) (hd : measured d U V)
    (he : ∀ i≤n, |powers U i-A i|≤E i) :
    |powers U (n+1)-combine n p A V|≤U.length*(B*d)+surcharge n p E := by
  rw [←recovers hp U,combine,combine,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add
    (transmit hd fun _ hx _ hy h => (hg _ hx _ hy).trans (mul_le_mul_of_nonneg_left h hb))
    (spent _ he))

theorem corrected (hn : 1≤n) (hd : measured d U V) :
    |powers U (n+1)-combine n (decode n) (powers U) V|≤U.length*((lip n:ℝ)*d) := by
  have hp : admissible n (decode n) := ⟨primitive_degree ..,monic hn⟩
  have ht := accuracy hp (fun _ hx _ hy => stability n hx hy) (lip_pos n).le hd
    (A:=powers U) (E:=fun _ => 0) (by simp)
  simpa [surcharge] using ht

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.transmit
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.transmit_raw
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.recovers
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.spent
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.accuracy
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.corrected
