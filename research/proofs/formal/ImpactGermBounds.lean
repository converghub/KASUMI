import ImpactGermRisk

/-! Restrictions on the model class change the answer. A common lower
bound on specific energy gives a strict upper heat bound. Nonnegative
reversible work instead gives a closed upper endpoint. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine

variable {l r : Body} {x : X} {ν : Vec} {D a b L : ℝ} {u : Caloric}

theorem floor_iff (L : ℝ) (u : Caloric) :
    Floor L u ↔ ∀ τ s, 0 < τ → L ≤ u.U τ s := by
  constructor
  · exact fun h τ s hτ => (h τ s hτ).le
  intro h τ s hτ
  obtain ⟨t,ht⟩ := exists_lt s
  exact (h τ t hτ).trans_lt (u.increases τ hτ ht)

def floorCap (l r : Body) (x : X) (ν : Vec) (D L : ℝ) :=
  (outletEnergy l r x ν D - L) * |rate l x ν D|

theorem floor_cap (h : SolidFront l r x ν D u a b) (hl : Floor L u) :
    heating l r x ν D u a b < floorCap l r x ν D L := by
  rw [mixed_heat h,mul_comm,floorCap]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left (hl _ _ (mixed_positive h)) _)
    (abs_pos.mpr h.crossing)

theorem floor_range (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hl : Floor L u) (q : ℝ) :
    (∃ v, Preserves u v ∧ Floor L v ∧ Alternative l r x ν D u v a b ∧
      heating l r x ν D v a b = q) ↔ 0 < q ∧ q < floorCap l r x ν D L := by
  constructor
  · rintro ⟨v,_,hf,ha,rfl⟩
    exact ⟨(heating_sign ha.front).2.mpr hs,floor_cap ha.front hf⟩
  rintro ⟨hq,hc⟩
  obtain ⟨hd,ht⟩ := orientation h hs hv
  have hm := abs_pos.mpr h.crossing
  have he : L < required l r x ν D q := by
    rw [required,lt_sub_comm]
    exact (div_lt_iff₀ hm).mpr hc
  have hn : ContinuousAt (u.U (mixed l r x ν D a b).1) (outletEntropy l x ν D a b) := by
    unfold mixed outletEntropy
    split
    · exact h.right.thermal.continuousAt
    exact h.left.thermal.continuousAt
  rw [required,←outlet_value h] at he
  obtain ⟨v,hv',hf⟩ := tuned_floor (mixed_positive h) hd ht hn (div_pos hq hm)
    (hl _ _ (mixed_positive h)) he
  obtain ⟨ha,he'⟩ := tuned_mixed h hv'
  exact ⟨v,hv'.toPreserves,hf hl,ha,he'.trans (mul_div_cancel₀ q hm.ne')⟩

theorem floor_minimax (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hl : Floor L u) (y r₀ : ℝ) :
    let C := floorCap l r x ν D L
    (∀ v, Preserves u v → Floor L v → Alternative l r x ν D u v a b →
      |heating l r x ν D v a b-y| ≤ r₀) ↔ |y-C/2| + C/2 ≤ r₀ := by
  have hm := open_minimax ((heating_sign h).1.trans_lt (floor_cap h hl)) y r₀
  simp only [zero_add,sub_zero] at hm
  dsimp only
  rw [←hm]
  constructor
  · intro ht q hq
    obtain ⟨v,hp,hf,ha,rfl⟩ := (floor_range h hs hv hl q).mpr hq
    exact ht v hp hf ha
  exact fun ht _ _ hf ha => ht _ ⟨(heating_sign ha.front).2.mpr hs,floor_cap ha.front hf⟩

def thermalJump (l r : Body) (x : X) (ν : Vec) (D : ℝ) :=
  normal (thermal r) x ν D - normal (thermal l) x ν D

theorem reversible_range (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (q : ℝ) :
    (∃ v, Preserves u v ∧ Alternative l r x ν D u v a b ∧
      0 ≤ isentropic l r x ν D v a b ∧ heating l r x ν D v a b = q) ↔
    0 < q ∧ q ≤ thermalJump l r x ν D := by
  constructor
  · rintro ⟨v,_,ha,hc,rfl⟩
    rw [split ha] at hc
    exact ⟨(heating_sign ha.front).2.mpr hs,sub_nonneg.mp hc⟩
  rintro ⟨hq,ht⟩
  obtain ⟨v,hp,ha,he⟩ := either_direction h hs hv hq
  refine ⟨v,hp,ha,?_,he⟩
  rw [split ha,he]
  exact sub_nonneg.mpr ht

theorem reversible_minimax (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x)
    (ht : 0 < thermalJump l r x ν D) (y r₀ : ℝ) :
    let J := thermalJump l r x ν D
    (∀ v, Preserves u v → Alternative l r x ν D u v a b →
      0 ≤ isentropic l r x ν D v a b → |heating l r x ν D v a b-y| ≤ r₀) ↔
    |y-J/2| + J/2 ≤ r₀ := by
  have hm := open_minimax ht y r₀
  simp only [zero_add,sub_zero] at hm
  constructor
  · intro hb
    apply hm.mp
    rintro q ⟨hq,hq'⟩
    obtain ⟨v,hp,ha,hc,rfl⟩ := (reversible_range h hs hv q).mpr ⟨hq,hq'.le⟩
    exact hb v hp ha hc
  intro hb v hp ha hc
  have hh := (reversible_range h hs hv _).mp ⟨v,hp,ha,hc,rfl⟩
  rw [←le_sub_iff_add_le,abs_le] at hb
  rw [abs_le]
  constructor <;> linarith only [hb.1,hb.2,hh.1,hh.2]

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.floor_iff
#print axioms Kasumi.Impact.Interface.Germ.floor_cap
#print axioms Kasumi.Impact.Interface.Germ.floor_range
#print axioms Kasumi.Impact.Interface.Germ.floor_minimax
#print axioms Kasumi.Impact.Interface.Germ.reversible_range
#print axioms Kasumi.Impact.Interface.Germ.reversible_minimax
