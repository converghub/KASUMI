import ImpactBlockingBoost

/-! Every run of accepted samples succeeds within 13 times the binary
length of the table size. Each candidate sample is drawn independently
with replacement from the current multiplicities. The count below covers
accepted rounds and is independent of their order or the input magnitudes. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

theorem ratio {n k : ℕ} (hn : n < 2^k) :
    (9^(13*k) * n)^4 < (8^(13*k))^4 * 2^(13*k) := by
  calc
    _ < (9^(13*k) * 2^k)^4 :=
      Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hn (by positivity)) (by decide)
    _ = ((9^13)^4 * 2^4)^k := by
      rw [pow_mul,← mul_pow,pow_right_comm,mul_pow]
    _ ≤ ((8^13)^4 * 2^13)^k := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow,pow_right_comm,pow_mul,pow_mul 2]

variable [Fintype ι] [Nonempty ι] [NeZero m]
  {weights : ℕ → ι → ℕ} {draws : ℕ → Fin m → ι}

theorem runs (d : Data ι) (hm : 63 ≤ m) :
    ∃ (weights : ℕ → ι → ℕ) (draws : ℕ → Fin m → ι), Run d weights draws := by
  let State := {p : ι → ℕ // ∀ i, 0 < p i}
  have he (x : State) : ∃ f : Fin m → ι, Accept d x.val f := available d x.property hm
  choose f hf using he
  let step (x : State) : State := ⟨boost d x.val (f x),boost_positive d x.property _⟩
  let w (k : ℕ) := Nat.rec (motive := fun _ => State) ⟨fun _ => 1,fun _ => one_pos⟩
    (fun _ x => step x) k
  exact ⟨fun k => (w k).val,fun k => f (w k),rfl,fun k => hf (w k),fun k => rfl⟩

theorem logarithmic (h : Run d weights draws) :
    ∃ j < 13 * ((Fintype.card ι).log2 + 1), ∀ i, ¬ changes d (draws j) i := by
  let n := Fintype.card ι
  let k := n.log2 + 1
  have hn : n < 2^k := (Nat.log2_lt (Fintype.card_pos.ne')).mp (by exact Nat.lt_succ_self _)
  by_contra h0
  have hh : ∀ j < 13*k, ¬ ∀ i, ¬ changes d (draws j) i :=
    fun j hj hj' => h0 ⟨j,hj,hj'⟩
  obtain ⟨g,hg⟩ := compressed d id
  apply not_le.mpr (ratio hn)
  calc
    _ ≤ (8^(13*k))^4 * (total (weights (13*k)))^4 :=
      Nat.mul_le_mul_left _ ((lower_growth (g := g) h hg hh).trans (product_le _ _))
    _ = (8^(13*k) * total (weights (13*k)))^4 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (upper_growth h _) _

theorem accepted_fraction (h : Run d weights draws) (hm : 63 ≤ m) (j : ℕ) :
    total (weights j)^m ≤
    2 * (∑ f : Fin m → ι, if Accept d (weights j) f then weight (weights j) f else 0) :=
  half d (positive (all_positive h j)) hm

theorem exact_solution {K : Subfield ℝ} (hk : Input K d.t d.τ d.σ d.p d.q d.A)
    (h : Run d weights draws) :
    ∃ j < 13 * ((Fintype.card ι).log2 + 1), ∃ r w,
      Stationary (rows d (draws j)) (score d (draws j)) r w ∧
      Stationary (width d.t d.τ d.σ d.p d.q d.A) (score d (draws j)) r
        (reindex (embed (draws j)) w) ∧
      score d (draws j) ∈ K ∧ quoteOver K r ∧ weightOver K w ∧
      ((∃ v, Strict (sensor d.t d.τ d.σ d.p d.q d.A) v) ↔ 0 < score d (draws j)) := by
  obtain ⟨j,hj,hs⟩ := logarithmic h
  obtain ⟨u,r,w,he,hu,hr,hw⟩ := peak_over (subinput (draws j) hk) d.pos
  have hf := certificate he hs
  refine ⟨j,hj,r,w,?_⟩
  rw [value (d := d) he]
  exact ⟨he,hf,hu,hr,hw,decision d.pos hf⟩

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.ratio
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.runs
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.logarithmic
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.accepted_fraction
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.exact_solution
