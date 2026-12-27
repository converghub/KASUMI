import ConditionDesign

/-! Arbitrary rational finite unions inside [55,64] occur as exact product sets on the same physical two-tile history. A singleton interval gives an isolated point and an empty union gives inconsistent data. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {U V : List (ℚ × ℚ)} {b : ℚ × ℚ} {x z d : ℝ}

def patternPossible (U : List (ℚ × ℚ)) (x : ℝ) :=
  Legal (matrices (plain pairData)) (convertAll (plain pairData) [patternBand U])
    (limitsQ (plain pairData)) x

theorem prescribed (h : Spread U) :
    patternPossible U x ↔ Member U (64-x) := by
  have ho := plain_basis pair_basis
  unfold patternPossible
  rw [conforms_iff 0 (fun _ => 0) 0 0 ho]
  constructor
  · rintro ⟨A,hA,rfl⟩
    have hs := (sensor_equiv _ _ _ _ ho (pattern_valid U)).mpr hA
    obtain ⟨hn,hf,hp⟩ := (sensor_iff _ _ _ _ pair_basis).mp hs
    obtain ⟨d,hd,he⟩ := pair_list A hn ((pair_agrees A hn).mp hf)
    rw [pair_product A he,sub_sub_cancel]
    exact (pattern_test 0 (fun _ => 0) 0 0 h hd he).mp (hp _ List.mem_cons_self)
  intro hm
  have hz := inside_range h hm
  have he := Real.sq_sqrt hz.1
  have hd : Real.sqrt (64-x) ∈ Set.Icc (-3:ℝ) 3 :=
    ⟨by linarith only [Real.sqrt_nonneg (64-x)],by nlinarith only [he,hz.2]⟩
  let A : Train pairRange := ⟨[5-Real.sqrt (64-x),5+Real.sqrt (64-x)],pair_valid hd⟩
  have hl : A.points=[5-Real.sqrt (64-x),5+Real.sqrt (64-x)] := rfl
  have hn : A.points.length=2 := rfl
  have ha : powers A.points 1=10 := by simp [hl,powers,testSum];ring
  refine ⟨A,(sensor_equiv _ _ _ _ ho (pattern_valid U)).mp
    ((sensor_iff _ _ _ _ pair_basis).mpr ⟨hn,(pair_agrees A hn).mpr ha,?_⟩),?_⟩
  · refine List.forall_mem_cons.mpr ⟨(pattern_test _ _ _ _ h hd hl).mpr ?_,by simp⟩
    rwa [he]
  rw [pair_product A hl,he,sub_sub_cancel]

theorem arbitrary_islands (h : Spread U) :
    patternPossible U x ↔ ∃ b∈U, x∈Set.Icc (64-(b.2:ℝ)) (64-(b.1:ℝ)) := by
  rw [prescribed h]
  constructor
  · rintro ⟨b,hb,hv⟩
    exact ⟨b,hb,by constructor <;> linarith only [hv.1,hv.2]⟩
  rintro ⟨b,hb,hv⟩
  exact ⟨b,hb,by constructor <;> linarith only [hv.1,hv.2]⟩

theorem nonempty_pattern (h : Spread U) :
    Possible (matrices (plain pairData)) (convertAll (plain pairData) [patternBand U])
      (limitsQ (plain pairData)) ↔ U≠[] := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,hb,_⟩ := (arbitrary_islands h).mp hx
    exact List.ne_nil_of_mem hb
  intro hn
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil U hn
  have hv : (b.1:ℝ)≤b.2 := by exact_mod_cast (h.1 b hb).2.1
  exact ⟨_,(arbitrary_islands h).mpr ⟨b,hb,le_rfl,sub_le_sub_left hv _⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.prescribed
#print axioms Kasumi.Condition.arbitrary_islands
#print axioms Kasumi.Condition.nonempty_pattern
