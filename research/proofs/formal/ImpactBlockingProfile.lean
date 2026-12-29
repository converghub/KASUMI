import ImpactBlockingWidth

/-! For fixed prices the exact conditional energy set is an interval.
The reduced program optimizes its width without materializing the matrix of pairs. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {i j : ι}

theorem closed_width (h : Minima t τ σ A r i j) :
    Feasible (width t τ σ p q A) v r ↔
    p ≤ r.1 ∧ q ≤ r.2 ∧ v ≤ low t τ σ A r i + high t τ σ A r j := by
  constructor
  · intro he
    have hx := he (.inr false)
    have hy := he (.inr true)
    have hz := he (.inl (i,j))
    rw [threshold_eval.1,sub_nonneg] at hx
    rw [threshold_eval.2,sub_nonneg] at hy
    rw [pair_eval,sub_nonneg] at hz
    exact ⟨hx,hy,hz⟩
  rintro ⟨hx,hy,hz⟩ (⟨k,l⟩|(_|_))
  · exact le_trans (by rw [pair_eval]; exact sub_nonneg.mpr hz) (worst_pair h k l)
  · rw [threshold_eval.1,sub_nonneg]; exact hx
  rw [threshold_eval.2,sub_nonneg]
  exact hy

theorem open_width (h : Minima t τ σ A r i j) :
    (∀ z, 0 < eval (width t τ σ p q A z) v r) ↔
    p < r.1 ∧ q < r.2 ∧ v < low t τ σ A r i + high t τ σ A r j := by
  constructor
  · intro he
    have hx := he (.inr false)
    have hy := he (.inr true)
    have hz := he (.inl (i,j))
    rw [threshold_eval.1,sub_pos] at hx
    rw [threshold_eval.2,sub_pos] at hy
    rw [pair_eval,sub_pos] at hz
    exact ⟨hx,hy,hz⟩
  rintro ⟨hx,hy,hz⟩ (⟨k,l⟩|(_|_))
  · exact lt_of_lt_of_le (by rw [pair_eval]; exact sub_pos.mpr hz) (worst_pair h k l)
  · rw [threshold_eval.1,sub_pos]; exact hx
  rw [threshold_eval.2,sub_pos]
  exact hy

theorem open_sensor (h : Minima t τ σ A r i j) :
    (∀ z, 0 < eval (sensor t τ σ p q A z) u r) ↔
    p < r.1 ∧ q < r.2 ∧ u ∈ Ioo (-low t τ σ A r i) (high t τ σ A r j) := by
  constructor
  · intro he
    have hx := he (.inr false)
    have hy := he (.inr true)
    have h1 := he (.inl (i,false))
    have h2 := he (.inl (j,true))
    change 0 < eval (threshold p q false) u r at hx
    change 0 < eval (threshold p q true) u r at hy
    rw [threshold_rows.1,sub_pos] at hx
    rw [threshold_rows.2,sub_pos] at hy
    rw [lower_slack] at h1
    rw [upper_slack] at h2
    exact ⟨hx,hy,by linarith,sub_pos.mp h2⟩
  rintro ⟨hx,hy,h1,h2⟩ (⟨k,_|_⟩|(_|_))
  · rw [lower_slack]
    linarith only [h1,h.left k]
  · rw [upper_slack,sub_pos]
    exact h2.trans_le (h.right k)
  · change 0 < eval (threshold p q false) u r
    rw [threshold_rows.1,sub_pos]; exact hx
  change 0 < eval (threshold p q true) u r
  rw [threshold_rows.2,sub_pos]
  exact hy

variable [Finite ι] [Nonempty ι]

theorem reduce :
    (∃ u, Strict (sensor t τ σ p q A) u) ↔ Strict (width t τ σ p q A) 0 := by
  constructor
  · rintro ⟨u,r,hr⟩
    obtain ⟨i,j,h⟩ := minima t τ σ A r
    obtain ⟨hx,hy,h1,h2⟩ := (open_sensor h).mp hr
    exact ⟨r,(open_width h).mpr ⟨hx,hy,by linarith⟩⟩
  rintro ⟨r,hr⟩
  obtain ⟨i,j,h⟩ := minima t τ σ A r
  obtain ⟨hx,hy,hz⟩ := (open_width h).mp hr
  exact ⟨(high t τ σ A r j-low t τ σ A r i)/2,r,
    (open_sensor h).mpr ⟨hx,hy,by linarith,by linarith⟩⟩

theorem baseline (t τ σ p q : ℝ) (A : ι → Reading) :
    ∃ v, v < 0 ∧ Strict (width t τ σ p q A) v := by
  let z : Quote := (p+1,q+1)
  obtain ⟨i,j,h⟩ := minima t τ σ A z
  let x := low t τ σ A z i + high t τ σ A z j
  refine ⟨min x 0-1,by linarith [min_le_right x 0],z,(open_width h).mpr ⟨?_,?_,?_⟩⟩
  · change p < p + 1; linarith
  · change q < q + 1; linarith
  change min x 0-1 < x
  linarith [min_le_left x 0]

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.closed_width
#print axioms Kasumi.Impact.Envelope.Blocking.open_width
#print axioms Kasumi.Impact.Envelope.Blocking.open_sensor
#print axioms Kasumi.Impact.Envelope.Blocking.reduce
#print axioms Kasumi.Impact.Envelope.Blocking.baseline
