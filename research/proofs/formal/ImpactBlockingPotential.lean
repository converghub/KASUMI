import ImpactBlockingRounds

/-! A residual budget at an arbitrary positive vector of weights. This
version counts unsuccessful accepted rounds from any intermediate state
and will control the cost of the rejection steps as well. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable [Fintype ι] {p : ι → ℕ} {g : Fin 4 → ι} {f : Fin m → ι} {k : ℕ}

def Budget (g : Fin 4 → ι) (p : ι → ℕ) (k : ℕ) :=
  (9^k * total p)^4 < (8^k)^4 * 2^k * weight p g

def rounds (ι : Type*) [Fintype ι] := 13 * ((Fintype.card ι).log2 + 1)

theorem start (g : Fin 4 → ι) : Budget g (fun _ => 1) (rounds ι) := by
  have he : Fintype.card ι < 2 ^ ((Fintype.card ι).log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  simpa [Budget,rounds,total,weight] using ratio he

theorem impossible (h : Budget g p 0) : False := by
  apply not_le.mpr h
  simpa using product_le p g

theorem decrease [Nonempty ι] [NeZero m] (hg : score d g = score d id)
    (h : Budget g p (k+1)) (ha : Accept d p f) (hn : ¬ ∀ i, ¬ changes d f i) :
    Budget g (boost d p f) k := by
  apply Nat.lt_of_mul_lt_mul_left (a := 8^4)
  have hu := small_sum ha
  have hl := doubled p (hits hg hn)
  calc
    _ = (9^k * (8 * total (boost d p f)))^4 := by ring
    _ ≤ (9^k * (9 * total p))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hu) _
    _ = (9^(k+1) * total p)^4 := by ring
    _ < (8^(k+1))^4 * 2^(k+1) * weight p g := h
    _ = 8^4 * ((8^k)^4 * 2^k * (2 * weight p g)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.start
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.impossible
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.decrease
