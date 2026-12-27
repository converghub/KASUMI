import WindowTable

/-! Encode each quota as constant, affine or quadratic closed polynomial constraints.
The upper cap uses a coefficient majorant over the initial product box. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

def coefficients : Rule → Pol
  | .fail => [-1]
  | .test .free => [1]
  | .test (.low r) => [1,-r]
  | .test (.high r) => [-1,r]
  | .omitOpen l u => [1,-(l+u),l*u]

def encode (I : Span) (r : Rule) : Band :=
  let p := coefficients r
  ⟨p,0,Q (mag p) (bound I)⟩

theorem degree (r : Rule) : (coefficients r).length≤3 := by
  cases r with
  | test e => cases e <;> simp [coefficients]
  | _ => simp [coefficients]

theorem outside_open (l u : ℚ) (x : ℝ) (h : l ≤ u) :
    0 ≤ (x-(l:ℝ))*(x-(u:ℝ)) ↔ x≤(l:ℝ) ∨ (u:ℝ)≤x := by
  have he : (l:ℝ) ≤ (u:ℝ) := by exact_mod_cast h
  constructor
  · intro hm
    by_contra! hx
    exact (not_lt.mpr hm) (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2))
  rintro (hx|hx)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr (hx.trans he))
  exact mul_nonneg (sub_nonneg.mpr (he.trans hx)) (sub_nonneg.mpr hx)

def normalize : Rule → Rule
  | .omitOpen a b => if a<b then .omitOpen a b else .test .free
  | r => r

theorem value (r : Rule) (x : ℝ) : 0 ≤ E (coefficients (normalize r)) x ↔ Obeys r x := by
  cases r with
  | fail => norm_num [normalize,coefficients,E,Obeys]
  | test e =>
    cases e <;> norm_num [normalize,coefficients,E,Obeys,FreeAt]
  | omitOpen a b =>
    by_cases h : a<b
    · have hr : E (coefficients (normalize (.omitOpen a b))) x=(x-(a:ℝ))*(x-(b:ℝ)) := by
        simp [normalize,coefficients,h,E]
        ring
      rw [hr]
      exact outside_open a b x h.le
    have he : (b:ℝ)≤(a:ℝ) := by exact_mod_cast not_lt.mp h
    have hx : x≤(a:ℝ) ∨ (b:ℝ)≤x := (le_total x (a:ℝ)).imp_right (he.trans ·)
    norm_num [normalize,h,coefficients,E,Obeys,hx]

def constraint (I : Span) (r : Rule) := encode I (normalize r)

theorem encode_ok (hx : x∈interval I) (r : Rule) : Holds (constraint I r) x ↔ Obeys r x := by
  simp only [Holds,constraint,encode,Set.mem_Icc,Rat.cast_zero,Q_cast]
  exact (and_iff_left (abs_le.mp (majorize _ hx)).2).trans (value ..)

theorem encode_list (hx : x∈interval I) (rs : List Rule) :
    (∀ b∈rs.map (constraint I), Holds b x) ↔ ∀ r∈rs, Obeys r x := by
  simp only [List.forall_mem_map,encode_ok hx]

end Kasumi.Window
#print axioms Kasumi.Window.degree
#print axioms Kasumi.Window.outside_open
#print axioms Kasumi.Window.value
#print axioms Kasumi.Window.encode_ok
#print axioms Kasumi.Window.encode_list
