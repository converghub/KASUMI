import ImpactGermFinite

/-! Probe design. A finite calibration gives a bounded error precisely
when it includes a downstream-volume probe at or below the upstream
entropy. Two bracketing probes give an exact open interval. The endpoints
need not be attained for the minimax radius to be sharp. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Set

theorem open_minimax {L H : ℝ} (hlh : L < H) (y r : ℝ) :
    (∀ q, L < q ∧ q < H → |q-y| ≤ r) ↔
      |y-(L+H)/2| + (H-L)/2 ≤ r := by
  rw [←le_sub_iff_add_le,abs_le]
  constructor
  · intro h
    have hl : y-r ≤ L := by
      by_contra! hn
      obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hn hlh)
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
      linarith only [h₁,(abs_le.mp (h q ⟨hq,h₂⟩)).1]
    have hh : H ≤ y+r := by
      by_contra! hn
      obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hlh hn)
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
      linarith only [h₂,(abs_le.mp (h q ⟨h₁,hq'⟩)).2]
    constructor <;> linarith only [hl,hh]
  rintro ⟨hl,hh⟩ q ⟨h₁,h₂⟩
  rw [abs_le]
  constructor <;> linarith only [hl,hh,h₁,h₂]

variable {K : Set (ℝ × ℝ)} {l r : Body} {x : X} {ν : Vec} {D a b α β : ℝ} {u : Caloric}

theorem probe_antitone (h : SolidFront l r x ν D u a b) :
    StrictAnti (probePower l r x ν D u a b) :=
  fun _ _ hs => mul_lt_mul_of_pos_right (sub_lt_sub_left
    (u.increases _ (mixed_positive h) hs) _) (abs_pos.mpr h.crossing)

theorem probe_center (h : SolidFront l r x ν D u a b) :
    probePower l r x ν D u a b (mixed l r x ν D a b).2 = heating l r x ν D u a b := by
  rw [mixed_heat h,probePower,mul_comm]

theorem probe_outlet (h : SolidFront l r x ν D u a b) :
    probePower l r x ν D u a b (outletEntropy l x ν D a b) = 0 := by
  rw [probePower,outlet_value h,sub_self,zero_mul]

theorem finite_unbounded_iff (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hk : K.Finite) :
    (∀ B, ∃ q, Reproduced K l r x ν D u a b q ∧ B < q) ↔
      ∀ s, ((mixed l r x ν D a b).1,s) ∈ K → (mixed l r x ν D a b).2 < s := by
  constructor
  · intro hb s hsk
    obtain ⟨q,hq,hq'⟩ := hb (probePower l r x ν D u a b s)
    obtain ⟨hl,he,_⟩ := ((finite_range h hu hs hv hk q).mp hq).2 s hsk
    rcases lt_trichotomy s (mixed l r x ν D a b).2 with hl'|he'|hh'
    · exact False.elim ((hl hl').not_le hq'.le)
    · rw [he',probe_center h,he he'] at hq'
      exact False.elim (lt_irrefl _ hq')
    exact hh'
  intro ho B
  obtain ⟨q,hq⟩ := exists_gt (max B (heating l r x ν D u a b))
  obtain ⟨hB,hq'⟩ := max_lt_iff.mp hq
  refine ⟨q,(finite_range h hu hs hv hk q).mpr
    ⟨((heating_sign h).2.mpr hs).trans hq',fun s hsk => ?_⟩,hB⟩
  have he := ho s hsk
  refine ⟨fun ht => False.elim (he.not_le ht.le),fun ht => False.elim (he.ne' ht),fun _ => ?_⟩
  exact ((probe_antitone h he).trans_eq (probe_center h)).trans hq'

def bracket (δ α β : ℝ) : Set (ℝ × ℝ) := {(δ,α),(δ,β)}

theorem two_probe_range (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x)
    (hl : α < (mixed l r x ν D a b).2) (hh : (mixed l r x ν D a b).2 < β)
    (he : β ≤ outletEntropy l x ν D a b) (q : ℝ) :
    Reproduced (bracket (mixed l r x ν D a b).1 α β) l r x ν D u a b q ↔
      probePower l r x ν D u a b β < q ∧ q < probePower l r x ν D u a b α := by
  rw [finite_range h hu hs hv (by unfold bracket; exact (finite_singleton _).insert _)]
  constructor
  · rintro ⟨_,hb⟩
    exact ⟨(hb β (by simp [bracket])).2.2 hh,(hb α (by simp [bracket])).1 hl⟩
  rintro ⟨hq,hq'⟩
  have hβ := ((probe_outlet h).symm.trans_le ((probe_antitone h).antitone he))
  refine ⟨hβ.trans_lt hq,fun s hsk => ?_⟩
  simp only [bracket,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq,true_and] at hsk
  rcases hsk with rfl|rfl
  · exact ⟨fun _ => hq',fun ht => False.elim (hl.ne ht),fun ht => False.elim (hl.not_le ht.le)⟩
  exact ⟨fun ht => False.elim (hh.not_le ht.le),fun ht => False.elim (hh.ne' ht),fun _ => hq⟩

theorem two_probe_minimax (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x)
    (hl : α < (mixed l r x ν D a b).2) (hh : (mixed l r x ν D a b).2 < β)
    (he : β ≤ outletEntropy l x ν D a b) (estimate radius : ℝ) :
    let P := probePower l r x ν D u a b
    (∀ q, Reproduced (bracket (mixed l r x ν D a b).1 α β) l r x ν D u a b q →
      |q-estimate| ≤ radius) ↔ |estimate-(P β+P α)/2| + (P α-P β)/2 ≤ radius := by
  simp only [two_probe_range h hu hs hv hl hh he]
  exact open_minimax (probe_antitone h (hl.trans hh)) estimate radius

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.open_minimax
#print axioms Kasumi.Impact.Interface.Germ.probe_antitone
#print axioms Kasumi.Impact.Interface.Germ.probe_center
#print axioms Kasumi.Impact.Interface.Germ.probe_outlet
#print axioms Kasumi.Impact.Interface.Germ.finite_unbounded_iff
#print axioms Kasumi.Impact.Interface.Germ.two_probe_range
#print axioms Kasumi.Impact.Interface.Germ.two_probe_minimax
