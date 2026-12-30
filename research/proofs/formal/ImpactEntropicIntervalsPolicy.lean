import ImpactEntropicTrials

/-! Deterministic decision rules for an arbitrary class of runs.
The observation is exact except for one optional additional scalar
with closed error bars. All rules are functions of the given data.
No measurability or computability condition on the rules is imposed. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Set

abbrev Rule := Datum → ℝ → ℝ

def feasible (D : Set Trial) (X : Trial → ℝ) (ε : ℝ) (r : Datum) (z : ℝ) :=
  {m | m ∈ D ∧ observed m = r ∧ |z-X m| ≤ ε}

def envelope (D : Set Trial) (X lo : Trial → ℝ) (ε : ℝ) : Rule :=
  fun r z => sSup (lo '' feasible D X ε r z)

def accepts (D : Set Trial) (X lo hi : Trial → ℝ) (ε : ℝ) (Q : Rule) :=
  ∀ m ∈ D, ∀ z, |z-X m| ≤ ε → Q (observed m) z ∈ Icc (lo m) (hi m)

def meets (D : Set Trial) (X : Trial → ℝ) (ε : ℝ) (m n : Trial) :=
  m ∈ D ∧ n ∈ D ∧ observed m = observed n ∧ |X m-X n| ≤ 2*ε

variable {D : Set Trial} {m n : Trial} {X lo hi : Trial → ℝ}
  {ε E K : ℝ} {r : Datum} {z : ℝ}

theorem overlap (hm : m ∈ feasible D X ε r z) (hn : n ∈ feasible D X ε r z) :
    meets D X ε m n := by
  have h := abs_sub_le (X m) z (X n)
  rw [abs_sub_comm (X m) z] at h
  exact ⟨hm.1,hn.1,hm.2.1.trans hn.2.1.symm,by linarith only [hm.2.2,hn.2.2,h]⟩

theorem envelope_ok (h : ∀ m n, meets D X ε m n → lo m ≤ hi n) :
    accepts D X lo hi ε (envelope D X lo ε) := by
  intro n hn z hz
  have h₁ : n ∈ feasible D X ε (observed n) z := ⟨hn,rfl,hz⟩
  have h₂ : lo n ∈ lo '' feasible D X ε (observed n) z := mem_image_of_mem lo h₁
  have h₃ : hi n ∈ upperBounds (lo '' feasible D X ε (observed n) z) := by
    rintro _ ⟨m,hm,rfl⟩
    exact h m n (overlap hm h₁)
  exact ⟨le_csSup ⟨_,h₃⟩ h₂,csSup_le ⟨_,h₂⟩ h₃⟩

theorem interval_policy :
    (∃ Q, accepts D X lo hi ε Q) ↔ ∀ m n, meets D X ε m n → lo m ≤ hi n := by
  refine ⟨?_,fun h => ⟨_,envelope_ok h⟩⟩
  rintro ⟨Q,h⟩ m n ⟨hm,hn,he,hs⟩
  obtain ⟨h₁,h₂⟩ := center_bounds (show |X m-X n|/2 ≤ ε by linarith only [hs])
  apply (h m hm _ h₁).1.trans
  rw [he]
  exact (h n hn _ h₂).2

theorem meets_reverse (h : meets D X ε m n) : meets D X ε n m :=
  ⟨h.2.1,h.1,h.2.2.1.symm,(abs_sub_comm _ _).trans_le h.2.2.2⟩

def uniformly (D : Set Trial) (X Y : Trial → ℝ) (ε E : ℝ) (Q : Rule) :=
  ∀ m ∈ D, ∀ z, |z-X m| ≤ ε → |Q (observed m) z-Y m| ≤ E

theorem additive_policy {Y : Trial → ℝ} :
    (∃ Q, uniformly D X Y ε E Q) ↔
      ∀ m n, meets D X ε m n → |Y m-Y n| ≤ 2*E := by
  have he : ∀ Q, uniformly D X Y ε E Q ↔
      accepts D X (fun m => Y m-E) (fun m => Y m+E) ε Q := by
    intro Q
    unfold uniformly accepts
    refine forall_congr' fun m => forall_congr' fun _ => forall_congr' fun z =>
      forall_congr' fun _ => ?_
    simp only [abs_le,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  rw [exists_congr he,interval_policy]
  constructor
  · intro h m n hm
    exact abs_le.mpr ⟨by linarith only [h n m (meets_reverse hm)],
      by linarith only [h m n hm]⟩
  intro h m n hm
  linarith only [(abs_le.mp (h m n hm)).2]

def factor (D : Set Trial) (X Y : Trial → ℝ) (ε K : ℝ) (Q : Rule) :=
  ∀ m ∈ D, ∀ z, |z-X m| ≤ ε → covers K (Q (observed m) z) (Y m)

theorem relative_policy {Y : Trial → ℝ} (hk : 0 < K) :
    (∃ Q, factor D X Y ε K Q) ↔
      ∀ m n, meets D X ε m n → Y n ≤ K^2*Y m := by
  have he : ∀ Q, factor D X Y ε K Q ↔
      accepts D X (fun m => Y m/K) (fun m => K*Y m) ε Q := by
    intro Q
    simp only [factor,covers,accepts,mem_Icc,div_le_iff₀' hk,and_comm]
  rw [exists_congr he,interval_policy]
  simp only [div_le_iff₀' hk,sq,mul_assoc]
  exact ⟨fun h m n hm => h n m (meets_reverse hm),fun h m n hm => h n m (meets_reverse hm)⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.overlap
#print axioms Kasumi.Impact.Entropic.envelope_ok
#print axioms Kasumi.Impact.Entropic.interval_policy
#print axioms Kasumi.Impact.Entropic.meets_reverse
#print axioms Kasumi.Impact.Entropic.additive_policy
#print axioms Kasumi.Impact.Entropic.relative_policy
