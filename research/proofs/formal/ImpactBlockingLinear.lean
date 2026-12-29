import ImpactBlockingAccounting

/-! Expected row scans for a two-stage algorithm. Each outer proposal
charges one scan of the full experiment and the expected scans of an inner
weighted solver on at most 12 floor(sqrt n) sites. A scan visits one site
once and compares both rows. The cost model excludes small fixed-size solves,
random draws, data structures and the bit cost of exact arithmetic. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

open Filter
open scoped Topology

def subdata (d : Data ι) (s : Finset ι) : Data (Fin s.card) :=
  ⟨d.t,d.τ,d.σ,d.p,d.q,d.A ∘ sites s,d.pos⟩

def inner (d : Data ι) (b : ℕ) (s : Finset ι) :=
  ∑' n, live (subdata d s) b n (fun _ => 1)

variable [Fintype ι] {b : ℕ}

def visits (d : Data ι) (b : ℕ) (s : Finset ι) : ℝ :=
  Fintype.card ι + (s.card:ℝ)*inner d b s

def perRound (n L : ℕ) : ℝ := n + 26*((L.log2:ℝ)+1)*L

def cost (d : Data ι) (m a b : ℕ) := ∑' j, expense d m a (visits d b) j ∅

theorem nonnegative_cost (d : Data ι) (b : ℕ) (s : Finset ι) : 0 ≤ visits d b s := by
  have he : 0 ≤ inner d b s := tsum_nonneg (fun n => live_nonneg _ _ n _)
  unfold visits
  positivity

theorem local_cost [NeZero b] (hb : 63 ≤ b) (d : Data ι) {L : ℕ}
    (hs : s.Nonempty) (hl : s.card ≤ L) : visits d b s ≤ perRound (Fintype.card ι) L := by
  letI : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  have he := (Sample.expected (subdata d s) hb).2.2
  rw [Fintype.card_fin] at he
  have hm : s.card.log2 ≤ L.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hl
  have hh : inner d b s ≤ 26*((L.log2:ℝ)+1) := by
    exact he.trans (by linarith only [show (s.card.log2:ℝ) ≤ L.log2 from Nat.cast_le.mpr hm])
  rw [visits,perRound,mul_comm (s.card:ℝ)]
  exact add_le_add_left (mul_le_mul hh (Nat.cast_le.mpr hl) (by positivity) (by positivity)) _

theorem per_linear {n : ℕ} (hn : 0 < n) :
    10 * perRound n (4*n.sqrt+sampleSize n) ≤ 37450*(n:ℝ) := by
  let L := 4*n.sqrt+sampleSize n
  have hL : 0 < L := (parameters hn).positive.trans_le (Nat.le_add_left _ _)
  have he : L.log2+1 ≤ L := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self _ hL.ne'
  have hs : L ≤ 12 * n.sqrt := by
    unfold L sampleSize
    omega
  have hh : (L.log2+1)*L ≤ 144*n := by
    calc
      _ ≤ (12*n.sqrt)*(12*n.sqrt) := Nat.mul_le_mul (he.trans hs) hs
      _ = 144*(n.sqrt*n.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le n)
  have hh' : ((L.log2:ℝ)+1)*L ≤ 144*(n:ℝ) := by exact_mod_cast hh
  change 10 * perRound n L ≤ _
  rw [perRound]
  linarith only [hh']

variable [Nonempty ι]

theorem finite_outer (hp : Parameters (Fintype.card ι) m a) (d : Data ι) :
    let live := fun n => expense d m a (fun _ => 1) n ∅
    Tendsto live atTop (𝓝 0) ∧ Summable live ∧ (∑' n, live n) ≤ 10 := by
  obtain ⟨he,hh⟩ := bound hp (C := 1) (fee := fun _ => 1) zero_le_one (fun _ _ _ => le_rfl)
    (fun _ _ => zero_le_one) d
  rw [mul_one] at hh
  exact ⟨he.tendsto_atTop_zero,he,hh⟩

theorem scan_cost [NeZero b] (hp : Parameters (Fintype.card ι) m a) (hb : 63 ≤ b) (d : Data ι) :
    Summable (fun j => expense d m a (visits d b) j ∅) ∧
    cost d m a b ≤ 10 * perRound (Fintype.card ι) (4*a+m) :=
  bound hp (by unfold perRound; positivity)
    (fun _ hs hl => local_cost hb d hs hl) (fun s _ => nonnegative_cost d b s) d

theorem linear (d : Data ι) :
    let n := Fintype.card ι
    let m := sampleSize n
    let a := n.sqrt
    (∃ keep draw, Run d m a keep draw) ∧
    (∀ keep draw, Run d m a keep draw → ∃ j < 5,
      (keep j ∪ draw j).card ≤ 12*a ∧ violations d (keep j ∪ draw j) = ∅) ∧
    Summable (fun j => expense d m a (visits d 63) j ∅) ∧
    cost d m a 63 ≤ 10 * perRound n (4*a+m) ∧
    cost d m a 63 ≤ 37450*(n:ℝ) := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hp := parameters hn
  have he := scan_cost hp (show 63 ≤ 63 from le_rfl) d
  refine ⟨runs hp d,?_,he.1,he.2,he.2.trans (per_linear hn)⟩
  intro keep draw h
  obtain ⟨j,hj,hf⟩ := five hp.positive h
  refine ⟨j,hj,(size_bound hp.positive h j).trans ?_,hf⟩
  unfold sampleSize
  omega

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.nonnegative_cost
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.local_cost
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.per_linear
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.finite_outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.scan_cost
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.linear
