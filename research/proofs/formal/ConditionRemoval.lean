import ConditionCover

/-! The complete indexed series forces deviation zero. Removing any one reading admits a second physically realized product, with no rounding argument. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}

theorem series_iff (m : ℕ) :
    MeasuredPrefix D g y₀ α tripleData (series m) A ↔ Fixed D g y₀ α A ∧ deviation A=0 := by
  constructor
  · rintro ⟨hn,hs,hf⟩
    have h : Fixed D g y₀ α A := ⟨hn,hs⟩
    refine ⟨h,(all_excluded (m:=m)).mp ⟨(cap_match D g y₀ α h m).mp
      (hf _ List.mem_cons_self),fun i hi => ?_⟩⟩
    exact (notch_match D g y₀ α h m i).mp (hf _ (in_series.mpr (.inr ⟨i,hi,rfl⟩)))
  rintro ⟨h,hz⟩
  obtain ⟨hh,hi⟩ := (all_excluded (m:=m)).mpr hz
  refine ⟨h.1,h.2,fun f hf => ?_⟩
  rcases in_series.mp hf with rfl|⟨i,he,rfl⟩
  · exact (cap_match D g y₀ α h m).mpr hh
  exact (notch_match D g y₀ α h m i).mpr (hi i he)

theorem nominal (m : ℕ) :
    ∃ A, MeasuredPrefix (a:=pairRange) D g y₀ α tripleData (series m) A ∧ deviation A=0 := by
  obtain ⟨A,hA,hz⟩ := realize_deviation D g y₀ α (c:=0) (by norm_num)
  exact ⟨A,(series_iff D g y₀ α m).mpr ⟨hA,hz⟩,hz⟩

theorem drop_lid (m : ℕ) :
    ∃ A, Fixed D g y₀ α A ∧ deviation A= -(exclusion m:ℝ) ∧
      ∀ b∈series m, b≠capChannel m → Match A b := by
  obtain ⟨hl,hu⟩ := base_room m
  obtain ⟨A,hA,hz⟩ := realize_deviation D g y₀ α (c:=-(exclusion m:ℝ))
    (by constructor <;> linarith)
  refine ⟨A,hA,hz,fun b hb hn => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (in_series.mp hb).resolve_left hn
  exact (notch_match D g y₀ α hA m i).mpr (near_zero hi hz.ge (by linarith))

theorem drop_sixth (hi : i≤m) :
    ∃ A, Fixed D g y₀ α A ∧ deviation A=(summit m i:ℝ) ∧
      ∀ b∈series m, b≠notchChannel m i → Match A b := by
  have hl : (0:ℝ)<summit m i := by exact_mod_cast summit_pos m i
  have hu := (room hi).2
  obtain ⟨A,hA,hz⟩ := realize_deviation D g y₀ α (c:=(summit m i:ℝ))
    (by constructor <;> linarith)
  refine ⟨A,hA,hz,fun b hb hn => ?_⟩
  rcases in_series.mp hb with rfl|⟨j,hj,rfl⟩
  · rw [cap_match D g y₀ α hA,hz]
    exact ⟨hl.le,by exact_mod_cast (summit_strict m).monotone hi⟩
  rw [notch_match D g y₀ α hA,hz]
  exact misses_others hi hj fun he => hn (congrArg _ he.symm)

theorem missing (hf : f∈series m) (hp : P⊆series m) (hn : f∉P) :
    ∃ A : Train pairRange, MeasuredPrefix D g y₀ α tripleData P A ∧ |deviation A|∈Set.Icc (exclusion m:ℝ) 1 := by
  rcases in_series.mp hf with rfl|⟨i,hi,rfl⟩
  · obtain ⟨A,hA,hz,hh⟩ := drop_lid D g y₀ α m
    exact ⟨A,⟨hA.1,hA.2,fun b hb => hh b (hp hb) fun he => hn (he ▸ hb)⟩,
      by rw [hz,abs_neg,abs_of_pos (base_room m).1];exact ⟨le_rfl,by linarith [(base_room m).2]⟩⟩
  obtain ⟨A,hA,hz,hh⟩ := drop_sixth D g y₀ α hi
  exact ⟨A,⟨hA.1,hA.2,fun b hb => hh b (hp hb) fun he => hn (he ▸ hb)⟩,
    by rw [hz,abs_of_pos (by exact_mod_cast summit_pos m i : (0:ℝ)<summit m i)]
       exact ⟨(room hi).1,by linarith [(room hi).2]⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.series_iff
#print axioms Kasumi.Condition.nominal
#print axioms Kasumi.Condition.drop_lid
#print axioms Kasumi.Condition.drop_sixth
#print axioms Kasumi.Condition.missing
