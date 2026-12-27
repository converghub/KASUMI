import LobeBuild

/-! Rational executable compensated measurement. All input moments and their uncertainty bounds are sums, not means. Both raw and low moment errors contribute. -/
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
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {T₀ : Train a} {t₀ : ℝ} {J : List ℝ} {u : History a n}
open Kasumi.BuriedFV
variable {Y : List ℚ} {P Q : ℕ → ℚ}

def dot (n : ℕ) (Q H : ℕ → ℚ) := ∑ i∈Finset.range (n+1), Q i*H i
def reduced (n : ℕ) (Q : ℕ → ℚ) (Y : List ℚ) :=
  (Y.map fun y => dot (n+1) Q (fun i => y^i)).sum
def convert (n : ℕ) (Y : List ℚ) (P E : ℕ → ℚ) (δ : ℚ) :=
  let C := (terms n).get
  let z := reduced n C Y-dot n C P
  let d := (n+1:ℚ)*error n δ+dot n (fun j => |C j|) E
  (z,d)
def realSeq (P : ℕ → ℚ) (i : ℕ) := (P i:ℝ)
def lifts (Y : List ℚ) := Y.map (fun y => (y:ℝ))

theorem base_sum (n : ℕ) (P : ℕ → ℚ) :
    (dot n (terms n).get P:ℝ)=lowerSum n (decode n) (realSeq P) := by
  simp only [dot,Rat.cast_sum,Rat.cast_mul,written,realSeq,lowerSum]

theorem noise_sum (n : ℕ) (P : ℕ → ℚ) :
    (dot n (fun j => |(terms n).get j|) P:ℝ)=surcharge n (decode n) (realSeq P) := by
  simp only [dot,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs,written,realSeq,surcharge]

theorem evaluated (n : ℕ) (y : ℚ) :
    (dot (n+1) (terms n).get (fun i => y^i):ℝ)=(decode n).eval (y:ℝ) := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt (show (decode n).natDegree≤n+1 from primitive_degree ..)
    (Nat.lt_succ_self _))]
  simp only [dot,Rat.cast_sum,Rat.cast_mul,written,Rat.cast_pow]

theorem aggregate (n : ℕ) (Y : List ℚ) :
    (reduced n (terms n).get Y:ℝ)=testSum (lifts Y) (fun x => (decode n).eval x) := by
  induction Y with
  | nil => simp [reduced,testSum,lifts]
  | cons y Y ih =>
    simp only [reduced,List.map_cons,List.sum_cons,Rat.cast_add,evaluated] at ih ⊢
    rw [ih]
    rfl

theorem converted (n : ℕ) (Y : List ℚ) (P E : ℕ → ℚ) (δ : ℚ) :
    ((convert n Y P E δ).1:ℝ)=combine n (decode n) (realSeq P) (lifts Y) ∧
    ((convert n Y P E δ).2:ℝ)=(n+1:ℝ)*((lip n:ℝ)*δ)+surcharge n (decode n) (realSeq E) := by
  simp only [convert,Rat.cast_sub,aggregate,base_sum,combine,Rat.cast_add,noise_sum,
    Rat.cast_mul,Rat.cast_one,Rat.cast_natCast,lift_error,and_self]

theorem digital (hn : 1≤n) (hu : U.length=n+1) (hd : measured δ U (lifts Y))
    (he : ∀ i≤n, |powers U i-P i|≤(Q i:ℝ)) :
    |powers U (n+1)-((convert n Y P Q δ).1:ℝ)|≤((convert n Y P Q δ).2:ℝ) := by
  rw [(converted ..).1,(converted ..).2]
  have hh := accuracy (n:=n) (p:=decode n) ⟨primitive_degree ..,monic hn⟩
    (fun _ hx _ hy => stability n hx hy) (lip_pos n).le hd (A:=realSeq P) (E:=realSeq Q) he
  simpa only [hu,Nat.cast_add,Nat.cast_one] using hh

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.base_sum
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.noise_sum
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.evaluated
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.aggregate
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.converted
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.digital
