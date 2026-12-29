import ImpactGaugeEnds
import ImpactGaugeCover
import ImpactGaugeBracket

/-! Reduction, outward rounding, clipping and endpoint filtering. These
relations specify the mathematical evidence required from a run. They do
not model the implementation of arithmetic, control flow or parsing. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def overlap (b v : Cell) : Cell := ⟨max b.lo v.lo,min b.hi v.hi⟩

def narrow (v : Cell) (bs : List Cell) :=
  (bs.map (fun b => overlap b v)).filter (fun b => decide (b.lo ≤ b.hi))

def physicalFilter (o : Shot) (bs : List Cell) :=
  bs.filter (fun b => decide (1 < b.hi ∧ (0 < o.p ∨ b.lo < o.G)))

def prior (o : Shot) : List Cell := [⟨1,o.G⟩]

variable {o : Shot} {a : Fluid} {tests first second : List Test} {available : Test → Bool}
variable {b v : Cell} {bs cs ds : List Cell} {g d e : ℝ}

theorem overlap_iff : contains (overlap b v) g ↔ contains b g ∧ contains v g := by
  simp [contains,overlap,and_assoc,and_left_comm,and_comm]

theorem narrow_iff (bs : List Cell) (v : Cell) (g : ℝ) :
    covers (narrow v bs) g ↔ covers bs g ∧ contains v g := by
  constructor
  · rintro ⟨c,hc,hm⟩
    obtain ⟨hc,_⟩ := List.mem_filter.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact ⟨⟨b,hb,(overlap_iff.mp hm).1⟩,(overlap_iff.mp hm).2⟩
  · rintro ⟨⟨b,hb,hm⟩,hv⟩
    have he := overlap_iff.mpr (And.intro hm hv)
    exact ⟨overlap b v,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b,hb,rfl⟩,
      decide_eq_true (he.1.trans he.2)⟩,he⟩

theorem physical_filter (bs : List Cell) (hg : g ∈ o.allowed) :
    covers (physicalFilter o bs) g ↔ covers bs g := by
  constructor
  · rintro ⟨b,hb,hm⟩
    exact ⟨b,(List.mem_filter.mp hb).1,hm⟩
  · rintro ⟨b,hb,hm⟩
    refine ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ⟨hg.1.trans_le hm.2,?_⟩⟩,hm⟩
    rcases o.pressure.eq_or_lt with hp|hp
    · exact Or.inr (hm.1.trans_lt (hg.2.2 hp.symm))
    · exact Or.inl hp

inductive Restrict (o : Shot) (available : Test → Bool) (tests : List Test)
    (bs : List Cell) : List Cell → ℝ → Prop where
  | empty (h : ¬live o (reduceTests o available tests)) : Restrict o available tests bs [] 0
  | run {v raw d} (h : live o (reduceTests o available tests))
      (hl : v.lo ≤ value (reduceTests o available tests).lo)
      (hr : value (reduceTests o available tests).hi ≤ v.hi)
      (loop : Refine o (reduceTests o available tests).pending (narrow v bs) raw d) :
      Restrict o available tests bs (physicalFilter o raw) d

theorem restrict_cover (h : Restrict o available tests bs cs d)
    (hc : compatible o tests g) (hb : covers bs g) : covers cs g := by
  cases h with
  | empty hn => exact (impossible hn ⟨g,hc⟩).elim
  | @run v raw _ _ hl hr loop =>
    rw [physical_filter raw hc.1]
    have hv : contains v g := hull_enclosure hc hl hr
    exact (refine_cover loop hc.1).1 ⟨(narrow_iff bs v g).mpr ⟨hb,hv⟩,
      ((reduce_tests o available tests g).mp hc).2.2⟩

theorem restrict_residual (h : Restrict o available tests bs cs d)
    (hg : g ∈ o.allowed) (hc : covers cs g) :
    covers bs g ∧ 0 ≤ d ∧ ∀ t ∈ (reduceTests o available tests).pending, -d ≤ score o t g := by
  cases h with
  | empty => simp [covers] at hc
  | @run v raw _ _ _ _ loop =>
    rw [physical_filter raw hg] at hc
    obtain ⟨hm,hk⟩ := (refine_cover loop hg).2 hc
    exact ⟨((narrow_iff bs v g).mp hm).1,refine_nonnegative loop,hk⟩

theorem prior_cover (hg : g ∈ o.allowed) : covers (prior o) g :=
  covers_single.mpr (allowed_closed hg)

theorem repeated_cover {again : Test → Bool}
    (one : Restrict o available first (prior o) bs d)
    (both : Restrict o again (first ++ second) bs cs e)
    (hc : compatible o (first ++ second) g) : covers bs g ∧ covers cs g := by
  have h₁ : compatible o first g := ⟨hc.1,(List.forall_mem_append.mp hc.2).1⟩
  have h₂ := restrict_cover one h₁ (prior_cover hc.1)
  exact ⟨h₂,restrict_cover both hc h₂⟩

theorem repeated_impossible {again : Test → Bool}
    (one : Restrict o available first (prior o) bs d)
    (both : Restrict o again (first ++ second) bs [] e) :
    ¬∃ g, compatible o (first ++ second) g := by
  rintro ⟨g,hg⟩
  have h := (repeated_cover one both hg).2
  simp [covers] at h

theorem repeated_algebraic {again : Test → Bool}
    (one : Restrict o available first (prior o) bs d)
    (both : Restrict o again (first ++ second) bs cs e)
    (hp : (reduceTests o again (first ++ second)).pending = []) :
    (∃ g, compatible o (first ++ second) g) ↔ cs ≠ [] := by
  constructor
  · intro h he
    subst cs
    exact repeated_impossible one both h
  · intro h
    apply (algebraic_iff hp).mpr
    cases both with
    | empty => exact (h rfl).elim
    | run k _ _ _ => exact k

theorem repeated_readings {again : Test → Bool} {L R : Load} {x y ε : ℝ}
    (one : Restrict o available (constraints L x x ε) (prior o) bs d)
    (both : Restrict o again (constraints L x x ε ++ constraints R y y ε) bs cs e)
    (ha : Fits o a) (hx : |(incident o a).star L-x| ≤ ε) (hy : |(incident o a).star R-y| ≤ ε) :
    covers bs a.g.γ ∧ covers cs a.g.γ :=
  repeated_cover one both ((two_gauges o L R x y ε a.g.γ).mpr ⟨a,ha,rfl,hx,hy⟩)

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.overlap_iff
#print axioms Kasumi.Impact.Gauge.narrow_iff
#print axioms Kasumi.Impact.Gauge.physical_filter
#print axioms Kasumi.Impact.Gauge.restrict_cover
#print axioms Kasumi.Impact.Gauge.restrict_residual
#print axioms Kasumi.Impact.Gauge.prior_cover
#print axioms Kasumi.Impact.Gauge.repeated_cover
#print axioms Kasumi.Impact.Gauge.repeated_impossible
#print axioms Kasumi.Impact.Gauge.repeated_algebraic
#print axioms Kasumi.Impact.Gauge.repeated_readings
