import ImpactBlockingRestrict

/-! Dimension and sensor budget. Four readings preserve the optimum in general.
At failure on an otherwise consistent experiment, three suffice. A conflict
requiring both additional comparisons needs only two readings. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {m : ℕ} {d p' q' : ℝ} {w : Weights (Cut ι)}

theorem pad {I : Finset ι} (he : I.Nonempty) (hc : I.card ≤ m) :
    ∃ f : Fin m → ι, ∀ i ∈ I, ∃ j, f j = i := by
  obtain ⟨i,hi⟩ := he
  letI : Nonempty I := ⟨⟨i,hi⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m) by simpa using hc)
  refine ⟨fun j => (Function.invFun e j).val,fun l hl => ?_⟩
  obtain ⟨j,h⟩ := Function.invFun_surjective e.injective (⟨l,hl⟩ : I)
  exact ⟨j,congrArg Subtype.val h⟩

variable [Finite ι] [Nonempty ι]

theorem unrestricted (ht : 0 < t) (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    Strict (width t τ σ 0 0 A) 0 := by
  obtain ⟨F,hF,hr⟩ := tight_table ht ha
  have hs : screened t (pair τ σ) 0 0 F :=
    ⟨hF,neg_pos.mpr (hF _).1.gradient.1,(hF _).1.gradient.2⟩
  exact reduce.mp ⟨_,sensor_enter ht hn hs hr⟩

theorem downward (ht : 0 < t) (hs : Strict (width t τ σ p q A) v) (hu : u ≤ v) :
    Strict (width t τ σ p q A) u := by
  obtain ⟨x,y,w,h⟩ := peak ht τ σ p q A
  exact (spectrum ht h _).mpr (hu.trans_lt ((spectrum ht h _).mp hs))

theorem four_readings (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w) :
    ∃ (f : Fin 4 → ι), ∃ b, Stationary (width t τ σ p q (A ∘ f)) u r b := by
  obtain ⟨I,B,he,hc,hn⟩ := helly ht.le
    (mt (spectrum ht h u).mp (lt_irrefl u))
  obtain ⟨f,hf⟩ := pad he (show I.card ≤ 4 by omega)
  exact ⟨f,saved ht.le hf hn h.feasible⟩

theorem three_readings (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (h0 : Strict (width t τ σ p' q' A) 0) (hu : u ≤ 0) :
    ∃ (f : Fin 3 → ι), ∃ b, Stationary (width t τ σ p q (A ∘ f)) u r b := by
  obtain ⟨I,B,he,hc,hn⟩ := floor_core ht.le
    (mt (spectrum ht h u).mp (lt_irrefl u)) (downward ht h0 hu)
  obtain ⟨f,hf⟩ := pad he hc
  exact ⟨f,saved ht.le hf hn h.feasible⟩

theorem two_readings (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hp : Strict (width t τ σ p q' A) 0) (hq : Strict (width t τ σ p' q A) 0) (hu : u ≤ 0) :
    ∃ (f : Fin 2 → ι), ∃ b, Stationary (width t τ σ p q (A ∘ f)) u r b := by
  obtain ⟨I,B,he,hc,hn⟩ := joint_core ht.le
    (mt (spectrum ht h u).mp (lt_irrefl u)) (downward ht hp hu) (downward ht hq hu)
  obtain ⟨f,hf⟩ := pad he hc
  exact ⟨f,saved ht.le hf hn h.feasible⟩

theorem test_threes (ht : 0 < t) (h0 : Strict (width t τ σ p' q' A) 0) :
    (∃ v, Strict (sensor t τ σ p q A) v) ↔
    ∀ f : Fin 3 → ι, ∃ v, Strict (sensor t τ σ p q (A ∘ f)) v := by
  constructor
  · exact fun h f => reduce.mpr (substrict f (reduce.mp h))
  intro he
  obtain ⟨u,r,w,h⟩ := peak ht τ σ p q A
  rw [decision ht h]
  by_contra! hu
  obtain ⟨f,b,hb⟩ := three_readings ht h h0 hu
  exact (not_lt.mpr hu) ((decision ht hb).mp (he f))

theorem test_twos (ht : 0 < t) (hp : Strict (width t τ σ p q' A) 0)
    (hq : Strict (width t τ σ p' q A) 0) :
    (∃ v, Strict (sensor t τ σ p q A) v) ↔
    ∀ f : Fin 2 → ι, ∃ v, Strict (sensor t τ σ p q (A ∘ f)) v := by
  constructor
  · exact fun h f => reduce.mpr (substrict f (reduce.mp h))
  intro he
  obtain ⟨u,r,w,h⟩ := peak ht τ σ p q A
  rw [decision ht h]
  by_contra! hu
  obtain ⟨f,b,hb⟩ := two_readings ht h hp hq hu
  exact (not_lt.mpr hu) ((decision ht hb).mp (he f))

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.pad
#print axioms Kasumi.Impact.Envelope.Blocking.unrestricted
#print axioms Kasumi.Impact.Envelope.Blocking.downward
#print axioms Kasumi.Impact.Envelope.Blocking.four_readings
#print axioms Kasumi.Impact.Envelope.Blocking.three_readings
#print axioms Kasumi.Impact.Envelope.Blocking.two_readings
#print axioms Kasumi.Impact.Envelope.Blocking.test_threes
#print axioms Kasumi.Impact.Envelope.Blocking.test_twos
