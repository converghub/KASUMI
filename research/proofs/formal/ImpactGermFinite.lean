import ImpactGermCalibration

/-! For finitely many exact thermodynamic probes only those on the
downstream isochore constrain the power. Every strict bound imposed
by the order of the sampled entropies is jointly sufficient. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Set

variable {K J : Set (ℝ × ℝ)} {u : Caloric} {δ a z : ℝ}

theorem gap_union (hk : Gap K u δ a z) (hj : Gap J u δ a z) : Gap (K ∪ J) u δ a z := by
  obtain ⟨R,L,H,hr,hl,hh,ho⟩ := hk
  obtain ⟨R',L',H',hr',hl',hh',ho'⟩ := hj
  refine ⟨min R R',max L L',min H H',lt_min hr hr',max_lt hl hl',lt_min hh hh',?_⟩
  rintro p (hp|hp) hd
  · exact (ho p hp (hd.trans (min_le_left _ _))).imp
      (fun e => e.trans_le (le_max_left _ _)) (fun e => (min_le_left _ _).trans_lt e)
  exact (ho' p hp (hd.trans (min_le_right _ _))).imp
    (fun e => e.trans_le (le_max_right _ _)) (fun e => (min_le_right _ _).trans_lt e)

theorem gap_singleton {τ s : ℝ}
    (h : τ = δ → u.U τ s < min (u.U δ a) z ∨ max (u.U δ a) z < u.U τ s) :
    Gap {(τ,s)} u δ a z := by
  obtain ⟨L,hL⟩ := exists_lt (min (u.U δ a) z)
  obtain ⟨H,hH⟩ := exists_gt (max (u.U δ a) z)
  by_cases hd : τ = δ
  · rcases h hd with hl|hh
    · obtain ⟨l,h₁,h₂⟩ := exists_between hl
      refine ⟨1,l,H,zero_lt_one,h₂,hH,?_⟩
      rintro p (rfl : p = (τ,s)) _
      exact Or.inl h₁
    obtain ⟨t,h₁,h₂⟩ := exists_between hh
    refine ⟨1,L,t,zero_lt_one,hL,h₁,?_⟩
    rintro p (rfl : p = (τ,s)) _
    exact Or.inr h₂
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hd)
  refine ⟨(τ-δ)^2/2,L,H,half_pos hp,hL,hH,?_⟩
  rintro p (rfl : p = (τ,s)) hr
  exact False.elim ((half_lt_self hp).not_le hr)

theorem finite_gap (hk : K.Finite)
    (h : ∀ s, (δ,s) ∈ K → u.U δ s < min (u.U δ a) z ∨ max (u.U δ a) z < u.U δ s) :
    Gap K u δ a z := by
  induction K,hk using Set.Finite.induction_on with
  | empty =>
    obtain ⟨L,hL⟩ := exists_lt (min (u.U δ a) z)
    obtain ⟨H,hH⟩ := exists_gt (max (u.U δ a) z)
    exact ⟨1,L,H,zero_lt_one,hL,hH,fun _ hp => False.elim hp⟩
  | @insert p K _ _ ih =>
    obtain ⟨τ,s⟩ := p
    rw [Set.insert_eq]
    refine gap_union (gap_singleton ?_) (ih (fun _ hp => h _ (mem_insert_of_mem _ hp)))
    rintro rfl
    exact h s (mem_insert _ _)

def probePower (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u : Caloric) (a b s : ℝ) :=
  (outletEnergy l r x ν D - u.U (mixed l r x ν D a b).1 s) * |rate l x ν D|

def ProbeBounds (K : Set (ℝ × ℝ)) (l r : Body) (x : X) (ν : Vec) (D : ℝ)
    (u : Caloric) (a b q : ℝ) :=
  let p := mixed l r x ν D a b
  ∀ s, (p.1,s) ∈ K →
    (s < p.2 → q < probePower l r x ν D u a b s) ∧
    (s = p.2 → q = heating l r x ν D u a b) ∧
    (p.2 < s → probePower l r x ν D u a b s < q)

variable {l r : Body} {x : X} {ν : Vec} {D b q : ℝ}

theorem probe_upper (h : SolidFront l r x ν D u a b) (s q : ℝ) :
    q < probePower l r x ν D u a b s ↔
      u.U (mixed l r x ν D a b).1 s < required l r x ν D q := by
  rw [probePower,required,lt_sub_comm,div_lt_iff₀ (abs_pos.mpr h.crossing)]

theorem probe_lower (h : SolidFront l r x ν D u a b) (s q : ℝ) :
    probePower l r x ν D u a b s < q ↔
      required l r x ν D q < u.U (mixed l r x ν D a b).1 s := by
  rw [probePower,required,sub_lt_comm,lt_div_iff₀ (abs_pos.mpr h.crossing)]

theorem finite_range (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hk : K.Finite) (q : ℝ) :
    Reproduced K l r x ν D u a b q ↔ 0 < q ∧ ProbeBounds K l r x ν D u a b q := by
  have hp := mixed_positive h
  constructor
  · intro hq
    obtain ⟨v,_,he,hf,rfl⟩ := reproduced_measured hu hq
    refine ⟨(heating_sign hf).2.mpr hs,fun s hsk => ?_⟩
    have e : v.U (mixed l r x ν D a b).1 s = u.U (mixed l r x ν D a b).1 s := he _ hsk
    rw [probe_upper h,probe_lower h,←(heat_iff_value hf _).mp rfl,←e]
    exact ⟨fun h' => v.increases _ hp h',fun h' => (heat_eq_iff h hf).mpr (h' ▸ e),
      fun h' => v.increases _ hp h'⟩
  rintro ⟨hq,ho⟩
  apply permitted_reproduced h hu
  by_cases ht : q = heating l r x ν D u a b
  · exact Or.inl ht
  refine Or.inr ⟨hs,hv,hq,finite_gap hk ?_⟩
  intro s hsk
  obtain ⟨hl,he,hh⟩ := ho s hsk
  rcases lt_trichotomy s (mixed l r x ν D a b).2 with hl'|he'|hh'
  · exact Or.inl (lt_min (u.increases _ hp hl') ((probe_upper h _ _).mp (hl hl')))
  · exact False.elim (ht (he he'))
  exact Or.inr (max_lt (u.increases _ hp hh') ((probe_lower h _ _).mp (hh hh')))

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.gap_union
#print axioms Kasumi.Impact.Interface.Germ.gap_singleton
#print axioms Kasumi.Impact.Interface.Germ.finite_gap
#print axioms Kasumi.Impact.Interface.Germ.probe_upper
#print axioms Kasumi.Impact.Interface.Germ.probe_lower
#print axioms Kasumi.Impact.Interface.Germ.finite_range
