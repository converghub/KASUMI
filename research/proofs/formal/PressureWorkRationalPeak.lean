import PressureWorkRationalCut

/-! Finite exact work peak certification on any interior rational maximizer. Neither the search nor its rate uses the unknown location or the stored face. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {b : ℝ} (hb : b ∈ Domain)
  {z : Vec V} (hz : Solves (interpolate g k hb) u z)

def directionAt (u : Vec E) (p : Vec V) (t : ℝ) :=
  rate g k p (exactTrial g k u t)

def chosenAt (u : Vec E) (p : Vec V) (j : ℕ) := march (directionAt g k u p) j firstBox

theorem trial_solves :
    Solves (interpolate g k hb) u (exactTrial g k u b) := by
  rw [exactTrial,dif_pos hb]
  exact solved ..

include hs hw

theorem zero_iff_peak (h₀ : 0 < b) (h₁ : b < 1) :
    directionAt g k u p b=0 ↔ PeakAt (workAt g k u p f) b := by
  rw [peak_interior g k hs hw p f (show b ∈ Domain from ⟨h₀.le,h₁.le⟩)
    (trial_solves g k _) h₀ h₁,directionAt,rate]
  constructor <;> intro he <;> linarith only [he]

theorem points_to_peak (hb' : b ∈ Domain) (hm : PeakAt (workAt g k u p f) b) :
    Directs (directionAt g k u p) b := by
  intro t ht he
  have hi : t ∈ Domain := ⟨ht.le,he.le⟩
  have hu := rate_upper g k hs hw p f hi (trial_solves g k (u:=u) hi) b hb'
  have hd : 0 ≤ (b-t)*directionAt g k u p t :=
    (le_add_iff_nonneg_right _).mp ((hm t hi).trans hu)
  have hn : b=t → directionAt g k u p t=0 := fun h =>
    (zero_iff_peak g k hs hw p f ht he).mpr (h ▸ hm)
  constructor
  · intro hp
    rcases lt_trichotomy b t with h|h|h
    · exact False.elim ((not_lt.mpr hd) (mul_neg_of_neg_of_pos (sub_neg.mpr h) hp))
    · exact False.elim (hp.ne' (hn h))
    exact h
  intro hp
  rcases lt_trichotomy b t with h|h|h
  · exact h
  · exact False.elim (hp.ne (hn h))
  exact False.elim ((not_lt.mpr hd) (mul_neg_of_pos_of_neg (sub_pos.mpr h) hp))

theorem rational_peak {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hr : b=(m:ℝ)/(n+m:ℝ)) (hb' : b ∈ Domain)
    (hp : PeakAt (workAt g k u p f) b) (j : ℕ) (hj : n+m ≤ j+2) :
    let t := chosenAt g k u p j
    0 < t ∧ t < 1 ∧ directionAt g k u p t=0 ∧ PeakAt (workAt g k u p f) t := by
  have h := points_to_peak g k hs hw p f hb' hp
  have hz := found_zero h j first_ordered hn hm hj ((first_located n m).trans hr.symm)
  obtain ⟨ht,he⟩ := march_inside (directionAt g k u p) j first_ordered
  exact ⟨ht,he,hz,(zero_iff_peak g k hs hw p f ht he).mp hz⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.trial_solves
#print axioms Kasumi.PressureWork.zero_iff_peak
#print axioms Kasumi.PressureWork.points_to_peak
#print axioms Kasumi.PressureWork.rational_peak
