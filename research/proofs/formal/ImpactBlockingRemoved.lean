import ImpactBlockingOne
import ImpactBlockingTrial
import ImpactBlockingReport

/-! A witness for every subtable omitting a given site. Both shock endpoints
are always retained. The two trials in a lower-bound test must pass at all
remaining sites and can yield a common noisy report. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Removal
open Quadratic Set Receipt

open Robust

variable {n m : ℕ} {D t : ℤ} {data : List Receipt.Row} {l r i : Fin data.length}
  {x y : Trial} {N : Set Quote} {f : Fin m → Fin data.length} {B : ℝ}

def kept (D t : ℤ) (data : List Receipt.Row) (l r i : Fin data.length) (x : Trial) :=
  let V := Surd.encode D t 0 0 data l r
  decide (0 < x.E ∧ (∀ j, j ≠ i → passes x (V (.inl (j,false))) = true ∧
    passes x (V (.inl (j,true))) = true) ∧ ∀ b, passes x (V (.inr b)) = true)

def withEnds (l r : Fin n) (f : Fin m → Fin n) : Fin (m+2) → Fin n :=
  Fin.cons l (Fin.cons r f)

theorem omitted {l r : Fin n} {f : Fin m → Fin n} {i : Fin n}
    (hl : l ≠ i) (hr : r ≠ i) (hf : ∀ j, f j ≠ i) : ∀ j, withEnds l r f j ≠ i := by
  simp only [withEnds,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨hl,hr,hf⟩

theorem realized (hD : 0 < D) (hc : CappedCheck.check D t data = true)
    (hx : kept D t data l r i x = true) (hf : ∀ j, f j ≠ i) :
    let A := table D data
    let p := target A l r
    ∃ F, screened (value D t) p 0 0 F ∧ Reads (A ∘ f) F ∧ F p = value x.E x.U ∧
      observe F p = prices x := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨ht,ha⟩ := CappedCheck.sound hc
  obtain ⟨F,hF,hr⟩ := tight_table ht ha
  obtain ⟨he,hj,hb⟩ := of_decide_eq_true hx
  have hz : ∀ z, 0 < eval (sensor (value D t) (table D data r).τ (table D data l).s 0 0
      (table D data ∘ f) z) (value x.E x.U) (prices x) := by
    have hh (z) := (passes_iff hD he (Surd.encode_sound hD t 0 0 data l r z)).mp
    have h0 : value D 0 = 0 := by simp [value]
    simp only [h0] at hh
    rintro (⟨j,_|_⟩|b)
    · exact hh (.inl (f j,false)) (hj _ (hf j)).1
    · exact hh (.inl (f j,true)) (hj _ (hf j)).2
    exact hh (.inr b) (hb b)
  obtain ⟨G,hG,hg,h1,h2⟩ := prescribe ht le_rfl le_rfl hF (subreads f hr) hz
  exact ⟨G,hG,reads_fits (subreads f hr) hg,h1,h2⟩

theorem conflict (hD : 0 < D) (hc : CappedCheck.check D t data = true)
    (hx : kept D t data l r i x = true) (hy : kept D t data l r i y = true)
    (hf : ∀ j, f j ≠ i) (h1 : l ≠ i) (h2 : r ≠ i)
    (hn : ∃ z ∈ N, ∃ w ∈ N, prices x + z = prices y + w)
    (hb : ∃ g, NoisyHeat (value D t) 0 0 (table D data ∘ withEnds l r f)
      0 (0 : Fin (m+1)).succ N g B) : value y.E y.U - value x.E x.U ≤ 2*B := by
  obtain ⟨g,hg⟩ := hb
  obtain ⟨F,hF,hr,h3,h4⟩ := realized hD hc hx (omitted h1 h2 hf)
  obtain ⟨G,hG,hs,h5,h6⟩ := realized hD hc hy (omitted h1 h2 hf)
  obtain ⟨z,hz,w,hw,hz'⟩ := hn
  have hx' := hg F hF hr z hz
  have hy' := hg G hG hs w hw
  rw [dissipation,(hr _).1] at hx'
  rw [dissipation,(hs _).1] at hy'
  change |(table D data r).U - F (target (table D data) l r) -
    g (observe F (target (table D data) l r) + z)| ≤ B at hx'
  change |(table D data r).U - G (target (table D data) l r) -
    g (observe G (target (table D data) l r) + w)| ≤ B at hy'
  rw [h3,h4,hz'] at hx'
  rw [h5,h6] at hy'
  linarith only [(abs_le.mp hx').2,(abs_le.mp hy').1]

theorem absent {f : Fin m → Fin (m+3)} :
    ∃ k : Fin (m+1), ∀ j, f j ≠ k.succ.succ := by
  by_contra! h
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j he
    have hh := hg i
    rw [he,hg j] at hh
    exact (Fin.succ_injective _ ((Fin.succ_injective _) hh)).symm
  have hp := Fintype.card_le_of_injective g hi
  simp at hp

end Kasumi.Impact.Envelope.Blocking.Removal
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.omitted
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.realized
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.conflict
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.absent
