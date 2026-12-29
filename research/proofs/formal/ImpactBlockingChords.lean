import ImpactBlockingRisk

/-! Affine minimax recovery from an arbitrary nonempty open convex set of
(energy, reported prices). A vertical chord has two indistinguishable endpoints.
All competitors here are unrestricted functions of the report. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

abbrev State := ℝ × Quote

def chords (U : Set State) : Set ℝ := {d | (d,(0 : Quote)) ∈ U-U}

def radius (U : Set State) : ℝ := sSup (chords U)/2

def Error (U : Set State) (g : Quote → ℝ) (B : ℝ) :=
  ∀ x ∈ U, |x.1 - g x.2| ≤ B

variable {U : Set State} {B d : ℝ} {g : Quote → ℝ}

theorem chord_iff : d ∈ chords U ↔ ∃ u r, (u,r) ∈ U ∧ (u+d,r) ∈ U := by
  constructor
  · rintro ⟨⟨v,s⟩,hv,⟨u,r⟩,hu,he⟩
    have h1 : v-u = d := congrArg Prod.fst he
    have h2 : s-r = 0 := congrArg Prod.snd he
    rw [sub_eq_zero.mp h2] at hv
    exact ⟨u,r,hu,by rwa [show u+d = v by linarith]⟩
  rintro ⟨u,r,h1,h2⟩
  exact Set.mem_sub.mpr ⟨_,h2,_,h1,by ext <;> simp⟩

theorem zero_chord (hn : U.Nonempty) : 0 ∈ chords U := by
  obtain ⟨x,hx⟩ := hn
  exact chord_iff.mpr ⟨x.1,x.2,hx,by simpa using hx⟩

theorem open_chords (ho : IsOpen U) : IsOpen (chords U) := by
  exact (show IsOpen (U-U) from ho.sub_right).preimage
    (show Continuous (fun d : ℝ => (d,(0 : Quote))) by fun_prop)

theorem longer (ho : IsOpen U) (hd : d ∈ chords U) : ∃ e ∈ chords U, d < e := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp (open_chords ho) d hd
  refine ⟨d+ε/2,h ?_,by linarith⟩
  rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hε)]
  linarith

theorem chord_bound (he : Error U g B) (hd : d ∈ chords U) : d ≤ 2*B := by
  obtain ⟨u,r,hu,hv⟩ := chord_iff.mp hd
  obtain ⟨h1,_⟩ := abs_le.mp (he _ hu)
  obtain ⟨_,h2⟩ := abs_le.mp (he _ hv)
  dsimp only at h1 h2
  linarith

theorem excludes (ho : IsOpen U) (he : Error U g B) : 2*B ∉ chords U := by
  intro h
  obtain ⟨e,he',hgt⟩ := longer ho h
  exact not_le.mpr hgt (chord_bound he he')

theorem lower (hn : U.Nonempty) (he : Error U g B) : radius U ≤ B := by
  rw [radius,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact csSup_le ⟨0,zero_chord hn⟩ (fun _ hd => chord_bound he hd)

theorem positive (hn : U.Nonempty) (ho : IsOpen U) (hb : BddAbove (chords U)) :
    0 < radius U := by
  obtain ⟨d,hd,hpos⟩ := longer ho (zero_chord hn)
  exact half_pos (hpos.trans_le (le_csSup hb hd))

theorem endpoint (ho : IsOpen U) (hb : BddAbove (chords U)) : 2*radius U ∉ chords U := by
  intro h
  obtain ⟨d,he,hgt⟩ := longer ho h
  exact not_le.mpr hgt (by unfold radius; linarith [le_csSup hb he])

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.chord_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.zero_chord
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.open_chords
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.longer
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.chord_bound
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.excludes
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.lower
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.positive
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.endpoint
