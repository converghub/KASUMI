import DeepFloorBias

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra Extra.Track
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {H V : Label h w → ℝ} {A X Y R T Q a b D B M z : ℝ}
  {p : Label h w} {L : List Dir} {n : ℕ} {c : Label h w → ℝ}

namespace Transit
variable (r : Transit h w n A X Y R T Q a b D B M)
include r

/-- A single test supports every imposed current between minus and plus Q.
The selected stream may depend on the imposed current. -/
theorem mount (hc : bounded H V A) (hx : ∀ p, |H p| ≤ X)
    (hy : ∀ p, |V p| ≤ Y) (hn : ∀ p, 0 ≤ c p) (hs : ∑ i, c i ≤ D)
    (hv : Covers H V n A (R-a) (T-b) c) (hz : |z| ≤ Q) :
    Nonempty (Adjust (bias H z) V (R+Q) T (2*M)) := by
  have hf (d : Dir) : ((n-2:ℕ):ℝ)*A ≤ 2*stepFee (R+Q) T d := by
    cases d <;> simp [stepFee,dy,dx] <;> first | exact r.turnH | exact r.turnV
  have hw : Windows march (reduced (bias H z) V (R+Q) T) (reduced H V (R-a) (T-b)) n c := by
    intro p L hl hb
    obtain ⟨s,t,ht⟩ := quadrant (same_source hc z) r.bank.source hf hl.le hb
    have h1 := chord_value hc p ht
    have h2 := hv p s t (ny L) (nx L) ((size_sum L).trans hl)
    rw [reduced_sum]
    unfold billRate at h2
    linarith only [h1,h2]
  have hg (p : Label h w) (d : Dir) : reduced H V (R-a) (T-b) p d ≤ B := by
    cases d <;> simp [reduced,send,stepFee,dy,dx]
    · linarith only [r.upperH,(abs_le.mp (hx p)).2]
    · linarith only [r.upperH,(abs_le.mp (hx (p.1-1,p.2))).1]
    · linarith only [r.upperV,(abs_le.mp (hy p)).1]
    linarith only [r.upperV,(abs_le.mp (hy (p.1,p.2-1))).2]
  have hfg (p : Label h w) (d : Dir) :
      reduced (bias H z) V (R+Q) T p d ≤ reduced H V (R-a) (T-b) p d := by
    have hp := drift_price H V hz R T a b p [d]
    simp only [value,add_zero] at hp
    exact (le_add_of_nonneg_right (add_nonneg
      (mul_nonneg r.positive.le (Nat.cast_nonneg _))
      (mul_nonneg r.bank.second.le (Nat.cast_nonneg _)))).trans hp
  obtain ⟨ψ,hψ,hφ⟩ := capped hw hn hs r.length hg r.sign hfg
    (fun _ _ he hp => ⟨r.large hc he hp,r.payment hc hz he hp⟩) r.bound
  refine ⟨⟨ψ,by simpa using hψ,?_,?_⟩⟩
  · intro y x
    have hu := hφ (y,x) .N
    have hv := hφ (y+1,x) .S
    simp [reduced,march,stepFee,send,dy,dx] at hu hv
    rw [abs_le]
    constructor <;> linarith only [hu,hv]
  intro y x
  have hu := hφ (y,x) .E
  have hv := hφ (y,x+1) .W
  simp [reduced,march,stepFee,send,dy,dx] at hu hv
  rw [abs_le]
  constructor <;> linarith only [hu,hv]

end Transit

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.Transit.mount
