import ImpactEntropicClosed

/-! Exact intervals of physical entropy production for the two
branches. The turning point, when attained, belongs only to the
rising branch. Zero production is excluded even at zero pressure. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

def risingValues (o : Shot) := Ioc (leftLimit o) (closed o (min (vertex o) (edge o)))
def fallingValues (o : Shot) := {s | vertex o < edge o ∧ 0 < s ∧
  closed o (edge o) ≤ s ∧ s < closed o (vertex o)}

def solutions (o : Shot) (s : ℝ) := {a | Fits o a ∧ a.production o.d = s}

variable {o : Shot} {a b : Fluid} {s : ℝ}

theorem rising_range :
    s ∈ risingValues o ↔ ∃ a ∈ solutions o s, coordinateOf o a ≤ vertex o := by
  let x := halfWidth o
  let m := min (vertex o) (edge o)
  have hl : x ≤ m := le_min (vertex_bounds o).1 (edge_gt o).le
  have hm : m ≤ vertex o := min_le_left _ _
  have hv := (vertex_bounds o).1
  constructor
  · rintro ⟨hu,hw⟩
    have hc : ContinuousOn (closed o) (Icc x m) :=
      fun _ ht => (closed_continuous ht.1).continuousWithinAt
    have he : closed o x < s := (closed_left o).trans_lt hu
    obtain ⟨y,hy,h⟩ := intermediate_value_Icc hl hc (show s ∈ Icc (closed o x)
      (closed o m) from ⟨he.le,hw⟩)
    have hx : x < y := hy.1.lt_of_ne (fun e => he.ne (e.symm ▸ h))
    have hz := hy.2.trans hm
    obtain ⟨a,ha,rfl⟩ := point_exists hx (hy.2.trans (min_le_right _ _))
      (hz.trans_lt (vertex_bounds o).2)
    exact ⟨a,⟨ha,(closed_at ha).symm.trans h⟩,hz⟩
  rintro ⟨a,⟨ha,rfl⟩,ht⟩
  obtain ⟨h₁,h₂,_⟩ := point_bounds ha
  have hk : coordinateOf o a ∈ Icc (halfWidth o) (vertex o) := ⟨h₁.le,ht⟩
  rw [risingValues,mem_Ioc,←closed_left,←closed_at ha]
  exact ⟨closed_rising o ⟨le_rfl,hv⟩ hk h₁,
    (closed_rising o).monotoneOn hk ⟨hl,hm⟩ (le_min ht h₂)⟩

theorem falling_range :
    s ∈ fallingValues o ↔ ∃ a ∈ solutions o s, vertex o < coordinateOf o a := by
  have hv := vertex_bounds o
  have he := edge_le o
  constructor
  · rintro ⟨hl,hp,hu,hw⟩
    have hc : ContinuousOn (closed o) (Icc (vertex o) (edge o)) :=
      fun _ ht => (closed_continuous (hv.1.trans ht.1)).continuousWithinAt
    obtain ⟨y,hy,h⟩ := intermediate_value_Icc' hl.le hc (show s ∈
      Icc (closed o (edge o)) (closed o (vertex o)) from ⟨hu,hw.le⟩)
    have hx := hy.1.lt_of_ne (fun e => hw.ne' (e.symm ▸ h))
    have hz : y < 1 := (hy.2.trans he).lt_of_ne (fun e => hp.ne'
      (h.symm.trans ((congrArg (closed o) e).trans (closed_right o))))
    obtain ⟨a,ha,rfl⟩ := point_exists (hv.1.trans_lt hx) hy.2 hz
    exact ⟨a,⟨ha,(closed_at ha).symm.trans h⟩,hx⟩
  rintro ⟨a,⟨ha,rfl⟩,ht⟩
  obtain ⟨_,h₂,h₃⟩ := point_bounds ha
  have hk : coordinateOf o a ∈ Icc (vertex o) 1 := ⟨ht.le,h₃.le⟩
  have hl := ht.trans_le h₂
  refine ⟨hl,a.production_pos o.rise,?_,?_⟩
  · rw [←closed_at ha]
    exact (closed_falling o).antitoneOn hk ⟨hl.le,he⟩ h₂
  rw [←closed_at ha]
  exact closed_falling o ⟨le_rfl,hv.2.le⟩ hk ht

theorem rising_unique (ha : a ∈ solutions o s) (hb : b ∈ solutions o s)
    (hl : coordinateOf o a ≤ vertex o) (hr : coordinateOf o b ≤ vertex o) : a = b := by
  have h := (closed_rising o).injOn ⟨(point_bounds ha.1).1.le,hl⟩
    ⟨(point_bounds hb.1).1.le,hr⟩ (by rw [closed_at ha.1,closed_at hb.1,ha.2,hb.2])
  exact ha.1.unique hb.1 (mul_right_cancel₀ (positive o).ne' h)

theorem falling_unique (ha : a ∈ solutions o s) (hb : b ∈ solutions o s)
    (hl : vertex o ≤ coordinateOf o a) (hr : vertex o ≤ coordinateOf o b) : a = b := by
  have h := (closed_falling o).injOn ⟨hl,(point_bounds ha.1).2.2.le⟩
    ⟨hr,(point_bounds hb.1).2.2.le⟩ (by rw [closed_at ha.1,closed_at hb.1,ha.2,hb.2])
  exact ha.1.unique hb.1 (mul_right_cancel₀ (positive o).ne' h)

theorem range_iff : (solutions o s).Nonempty ↔ s ∈ risingValues o ∪ fallingValues o := by
  rw [mem_union,rising_range,falling_range]
  constructor
  · rintro ⟨a,h⟩
    rcases le_or_gt (coordinateOf o a) (vertex o) with e|e
    · exact .inl ⟨a,h,e⟩
    exact .inr ⟨a,h,e⟩
  rintro (⟨a,h,_⟩|⟨a,h,_⟩) <;> exact ⟨a,h⟩

theorem double_iff :
    (∃ a b : Fluid, a.g.γ < b.g.γ ∧ solutions o s = {a,b}) ↔
      s ∈ risingValues o ∩ fallingValues o := by
  rw [mem_inter_iff,rising_range,falling_range]
  constructor
  · rintro ⟨a,b,h,he⟩
    have ha : a ∈ solutions o s := by rw [he]; simp
    have hb : b ∈ solutions o s := by rw [he]; simp
    have hv := (point_order o a b).mpr h
    have hn : a ≠ b := fun e => h.ne (congrArg (fun f : Fluid => f.g.γ) e)
    exact ⟨⟨a,ha,le_of_not_gt (fun k => hn (falling_unique ha hb k.le (k.trans hv).le))⟩,
      ⟨b,hb,lt_of_not_ge (fun k => hn (rising_unique ha hb (hv.le.trans k) k))⟩⟩
  rintro ⟨⟨a,ha,hl⟩,⟨b,hb,hr⟩⟩
  have hg := (point_order o a b).mp (hl.trans_lt hr)
  have hn : a ≠ b := fun e => hg.ne (congrArg (fun f : Fluid => f.g.γ) e)
  refine ⟨a,b,hg,?_⟩
  have h := exact_fibre ha.1 hb.1 hn (ha.2.trans hb.2.symm)
  rw [ha.2] at h
  exact h

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.rising_range
#print axioms Kasumi.Impact.Entropic.falling_range
#print axioms Kasumi.Impact.Entropic.rising_unique
#print axioms Kasumi.Impact.Entropic.falling_unique
#print axioms Kasumi.Impact.Entropic.range_iff
#print axioms Kasumi.Impact.Entropic.double_iff
