import SimplexDensity
import SimplexFacet

/-! The graph stores one rate per physical face. Its two local copies
acquire opposite signs. Under the P2 conformity and orientation checks,
the entire corrected normal traces then cancel, as do their moments. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {F G u v w : Field I} {A B : Tensor I} {Z Y : Scalar I} {σ τ : ℝ}
  {x : Pt I} {e : Labels I} {f : Side I} {n m k : ℕ}

def Opposite (e : Labels I) (f : Side I) (v w : Field I) :=
  ∀ x, OnFace f x → normal v f x + normal w (e f) (remap e x) = 0

omit [DecidableEq I] in
theorem poly_normal (hv : ∀ i, Poly n (v i)) (f : Side I) : Poly n (normal v f) := by
  cases f with
  | none => exact poly_sum univ (fun i _ => hv i)
  | some i => exact poly_neg (hv i)

omit [DecidableEq I] in
theorem opposite_test (h : Opposite e f v w) {p q : Scalar I} (hp : SharedTrace e f p q) :
    Opposite e f (carry v p) (carry w q) := by
  intro y hy
  rw [normal_carry,normal_carry,hp _ hy,← add_mul,h y hy,zero_mul]

theorem opposite_rates [Nonempty I] (R : Rule I m) (S : Rule I k)
    (hw : ∀ i, Poly n (w i)) (h : Opposite e f v w) (hm : n ≤ m) (hk : n+1 ≤ k) :
    rate R v f + rate R w (e f) = 0 := by
  have he := rule_local (p := normal v f) (q := -(normal w (e f) ∘ remap e)) R (f := f)
    (fun y _ hy => eq_neg_of_add_eq_zero_left (h y hy))
  rw [rate,rate,he,map_neg,remap_integral R S e f (poly_normal hw _) hm hk,
    neg_div,neg_add_cancel]

theorem opposite_update (h : Opposite e f v w) {δ η : Side I → ℝ} (hδ : δ f + η (e f) = 0)
    (c d : Index I n → ℝ) :
    Opposite e f (updated v δ c) (updated w η d) :=
  fun _ hx => paired_trace c d hx (remap_face e hx) (h _ hx) hδ

theorem match_rates [Nonempty I] (g : Geometry G B Y) (hv : ∀ i, Poly 2 (v i))
    (h : Opposite e f (applyMatrix A u) (applyMatrix B v)) (R : Rule I m) (S : Rule I k)
    (hm : Fintype.card I+1 ≤ m) (hk : Fintype.card I+2 ≤ k) :
    faceRate R A u f + faceRate R B v (e f) = 0 :=
  opposite_rates R S (poly_pull g hv) h hm hk

theorem shared_interface [Nonempty I] (gF : Geometry F A Z) (gG : Geometry G B Y)
    (hA : Density F A σ) (hB : Density G B τ) (hs : Opposed e σ τ)
    (hc : Contact e f F G) (hu : Contact e f u v) (hv : ∀ i, Poly 2 (v i))
    (R : Rule I m) (S : Rule I k) (hm : Fintype.card I+1 ≤ m) (hk : Fintype.card I+2 ≤ k)
    {t r : Side I → ℝ} (ht : t f + r (e f) = 0) (c d : Coeff I) :
    faceRate R A u f + faceRate R B v (e f) = 0 ∧
    Opposite e f (updated (applyMatrix A u) (increment t (faceRate R A u)) c)
      (updated (applyMatrix B v) (increment r (faceRate R B v)) d) := by
  have h : Opposite e f (applyMatrix A u) (applyMatrix B v) :=
    fun _ hx => contact_normal gF.shape gG.shape hA hB hs hc hu hx
  have hr := match_rates gG hv h R S hm hk
  refine ⟨hr,opposite_update h ?_ c d⟩
  unfold increment
  linarith

theorem transported_pair (gF : Geometry F A Z) (gG : Geometry G B Y)
    (hz : Z x ≠ 0) (hy : Y (remap e x) ≠ 0) (hx : OnFace f x)
    {δ η : Side I → ℝ} {c d : Coeff I}
    (hp : Opposite e f (updated (applyMatrix A u) δ c) (updated (applyMatrix B v) η d)) :
    normal (applyMatrix A (transport F Z u δ c)) f x +
      normal (applyMatrix B (transport G Y v η d)) (e f) (remap e x) = 0 := by
  rw [transport_trace gF hz _ _ _ hx,transport_trace gG hy _ _ _ (remap_face e hx),
    ← normal_updated _ _ c hx,← normal_updated _ _ d (remap_face e hx)]
  exact hp x hx

theorem opposite_boundary [Nonempty I] (R : Rule I m) (S : Rule I k)
    (hm : Fintype.card I+5 ≤ m) (hk : Fintype.card I+6 ≤ k)
    (hw : ∀ i, Poly (Fintype.card I+1) (w i))
    (h : Opposite e f v w) {p q r s : Scalar I}
    (hp : SharedTrace e f p q) (hr : SharedTrace e f r s) (hq : Poly 2 q) (hs : Poly 2 s) :
    rate R (carry v (fun x => p x * r x)) f +
      rate R (carry w (fun x => q x * s x)) (e f) = 0 :=
  opposite_rates R S (poly_carry hw (poly_mul hq hs))
    (opposite_test h (fun y hy => congrArg₂ (· * ·) (hp y hy) (hr y hy))) hm hk

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_normal
#print axioms Kasumi.Simplex.opposite_test
#print axioms Kasumi.Simplex.opposite_rates
#print axioms Kasumi.Simplex.opposite_update
#print axioms Kasumi.Simplex.match_rates
#print axioms Kasumi.Simplex.shared_interface
#print axioms Kasumi.Simplex.transported_pair
#print axioms Kasumi.Simplex.opposite_boundary
