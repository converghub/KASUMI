import ConditionStream

/-! Once the exact prefix is fixed, consistent powers of strictly lower order convey no additional information. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
theorem constant_below (o : PressureScan.Data) (hf : f∈P) (hk : f.degree<o.n) :
    (encoded o P f).p.length≤1 := by
  by_contra! hv
  have hh := Nat.mul_le_mul_right o.n (show 2≤(encoded o P f).p.length by omega)
  have h := degree_bound o hf
  omega

theorem short_constant {b : Band} (h : b.p.length≤1) (x y : ℝ) :
    Holds b x ↔ Holds b y := by
  rcases b with ⟨p,l,u⟩
  rcases p with _|⟨a,_|⟨b,p⟩⟩ <;> simp [Holds,E] at h ⊢

theorem prefix_pinned (h : Basis o a) (ha : MeasuredPrefix D g y₀ α o P A) :
    Pinned (plain o) A (Buried.product A) :=
  pinned_of_fits D g y₀ α (plain_basis h) ((unrestricted D g y₀ α h).mpr ha).1

theorem low_information (h : Basis o a) (hk : ∀ f∈P, f.degree<o.n)
    (ha : MeasuredPrefix D g y₀ α o P A) (B : Train a) :
    MeasuredPrefix D g y₀ α o P B ↔ MeasuredPrefix D g y₀ α o [] B := by
  constructor
  · exact fun hh => ⟨hh.1,hh.2.1,by simp⟩
  intro hb
  refine ⟨hb.1,hb.2.1,fun f hf => ?_⟩
  rw [←signal_exact (prefix_pinned D g y₀ α h hb) hf,
    short_constant (constant_below (plain o) hf (hk f hf)) _ (Buried.product A)]
  exact (signal_exact (prefix_pinned D g y₀ α h ha) hf).mpr (ha.2.2 f hf)

end Kasumi.Condition
#print axioms Kasumi.Condition.constant_below
#print axioms Kasumi.Condition.short_constant
#print axioms Kasumi.Condition.prefix_pinned
#print axioms Kasumi.Condition.low_information
