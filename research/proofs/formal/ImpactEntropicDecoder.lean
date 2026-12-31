import ImpactEntropicNear

/-! Exact total heating recovers the entire trial. At most one
branch bit is needed in addition to the primary data. The bit
can be obtained by thresholding the downstream temperature.
Here the bounded scalar error is applied after thresholding. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Film Set

def decodes (D : Set Trial) (X : Trial → ℝ) (ε : ℝ)
    (Q : Datum → ℝ → Option Trial) :=
  ∀ m ∈ D, ∀ z, |z-X m| ≤ ε → Q (observed m) z = some m

def selectTrial (D : Set Trial) (X : Trial → ℝ) (ε : ℝ)
    (r : Datum) (z : ℝ) : Option Trial := by
  classical
  exact if h : (feasible D X ε r z).Nonempty then some (Classical.choose h) else none

variable {D : Set Trial} {m n : Trial} {X : Trial → ℝ} {ε : ℝ}

theorem decode_iff :
    (∃ Q, decodes D X ε Q) ↔ ∃ Q, fiveRules D X ones ε 0 Q := by
  classical
  rw [five_exact]
  constructor
  · rintro ⟨Q,hQ⟩ m n ⟨hm,hn,he,hs⟩
    obtain ⟨h₁,h₂⟩ := center_bounds (show |X m-X n|/2 ≤ ε by linarith only [hs])
    have h := hQ m hm _ h₁
    rw [he,hQ n hn _ h₂] at h
    exact (Option.some.inj h).symm
  intro h
  refine ⟨selectTrial D X ε,fun m hm z hz => ?_⟩
  have hp : m ∈ feasible D X ε (observed m) z := ⟨hm,rfl,hz⟩
  have he : (feasible D X ε (observed m) z).Nonempty := ⟨_,hp⟩
  rw [selectTrial,dif_pos he]
  exact congrArg some (h _ m (overlap (Classical.choose_spec he) hp))

def branchBit (m : Trial) : ℝ :=
  if coordinateOf m.o m.a ≤ vertex m.o then -1 else 1

theorem thermal_bit (m : Trial) : branchBit m =
    if logTemperature m ≤ thermalReading m.o (vertex m.o) then -1 else 1 := by
  have hm := point_bounds m.fit
  have hv := vertex_bounds m.o
  have hx := positive m.o
  have aux {x y : ℝ} (hx : 0 < x) (hy : x < y) (hu : y < 1) :
      thermalReading m.o x < thermalReading m.o y := by
    unfold thermalReading
    apply add_lt_add_left
    apply inc hy (fun _ ht => L_deriv (hx.le.trans ht.1) (ht.2.trans_lt hu))
    intro t ht
    have h₁ := hx.trans ht.1
    have h₂ := sub_pos.mpr (ht.2.trans hu)
    positivity
  have h : thermalReading m.o (coordinateOf m.o m.a) ≤ thermalReading m.o (vertex m.o) ↔
      coordinateOf m.o m.a ≤ vertex m.o := by
    refine ⟨fun h => le_of_not_gt (fun e =>
      (not_le.mpr (aux (hx.trans_le hv.1) e hm.2.2)) h),?_⟩
    rintro he
    rcases he.eq_or_lt with e|e
    · rw [e]
    exact (aux (hx.trans hm.1) e hv.2).le
  simp only [branchBit,logTemperature,thermal_formula m.fit,h]

theorem bit_contrast (h : observed m = observed n) (hne : m ≠ n) :
    |branchBit m-branchBit n| = 2 := by
  have ho : m.o = n.o := congrArg Datum.shot h
  have hm : m.a ∈ solutions m.o (m.a.production m.o.d) := ⟨m.fit,rfl⟩
  have hn : n.a ∈ solutions m.o (m.a.production m.o.d) :=
    ⟨(align_data h).second,(observed_production h).symm⟩
  rw [branchBit,branchBit,←ho]
  split <;> split
  · exact (hne (same_trial h (rising_unique hm hn (by assumption) (by assumption)))).elim
  · norm_num
  · norm_num
  exact (hne (same_trial h (falling_unique hm hn (le_of_not_ge (by assumption))
    (le_of_not_ge (by assumption))))).elim

theorem bit_threshold :
    (∃ Q, decodes D branchBit ε Q) ↔ ε < 1 ∨ InjOn observed D := by
  rw [decode_iff,five_exact]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun he m hm n hn ho => h m n ⟨hm,hn,ho,?_⟩
    by_cases e : m = n
    · rw [e,sub_self,abs_zero]
      linarith only [he]
    rw [bit_contrast ho e]
    linarith only [he]
  rintro (h|h) m n ⟨hm,hn,ho,hs⟩
  · by_contra hn'
    rw [bit_contrast ho hn'] at hs
    linarith only [h,hs]
  exact h hm hn ho

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.decode_iff
#print axioms Kasumi.Impact.Entropic.thermal_bit
#print axioms Kasumi.Impact.Entropic.bit_contrast
#print axioms Kasumi.Impact.Entropic.bit_threshold
