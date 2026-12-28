import DeepFloorCompass

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Track Band
variable {X Y d A U V t R e F κ B z : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}
namespace Gale


theorem shift {I : Type} [Fintype I] {g : I → ℝ} (hb : Bound g t R e)
    (hc : Cup.Focus g t R e κ) (c : ℝ) :
    Bound g t (R+c) (e+t*c) ∧ Cup.Focus g t (R+c) (e+t*c) κ := by
  have he : t*(R+c)-(e+t*c) = t*R-e := by ring
  refine ⟨⟨hb.large,hb.slope,hb.skew,?_⟩,?_⟩
  · unfold Phase.Ready
    rw [he]
    exact hb.ready
  unfold Cup.Focus Slow.ReadyLow
  rw [he]
  exact hc

theorem fee_sum (hs : Mirror K.H.weight K.V.weight)
    (hb : Bound (face K.H.weight K.V.weight m k) t R e)
    (hc : Cup.Focus (face K.H.weight K.V.weight m k) t R e κ)
    (hn : 0 < m+k) (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (q : ℕ) (p : Label h w) (s r : Bool) :
    mass univ q (fun S => fee K A U V B z m k S p s r) ≤
      (Fintype.card (Label h w)).choose q *
        ((1/t)*(Cup.factor κ)*exp (-e))*exp (-((t*m/(m+k:ℕ))*(B-wind s z))) := by
  let c := (m:ℝ)*(B-wind s z)/(m+k:ℕ)
  obtain ⟨hb',hc'⟩ := shift hb hc c
  have h : ((m+k:ℕ):ℝ)*c = m*(B-wind s z) :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  have hv : (m+k:ℕ)*(R+c-1/t) ≤ billRate m k A (U+(B-wind s z)) V := by
    unfold billRate at *
    linarith only [h,hr]
  refine (Bill.fee_sum hs hb' hc' hn hv q p s r).trans_eq ?_
  rw [neg_add,exp_add,show t*c=t*m/(m+k:ℕ)*(B-wind s z) by unfold c; ring]
  ring

theorem damping {u : ℝ} (hu : 0 ≤ u) (hz : |z| ≤ B) :
    exp (-(u*(B-z))) + exp (-(u*(B-(-z)))) ≤ 1+exp (-(u*(2*B))) := by
  have h1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hu (sub_nonneg.mpr (abs_le.mp hz).2)))
  have h2 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hu (sub_nonneg.mpr
      (show -z ≤ B by linarith only [(abs_le.mp hz).1]))))
  have he : -(u*(2*B))=-(u*(B-z))+ -(u*(B-(-z))) := by ring
  rw [he,exp_add]
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

def unit (m k : ℕ) (B t e κ : ℝ) :=
  (1/t) * Cup.factor κ * exp (-e) * (1 + exp (-(t*m/(m+k:ℕ)*(2*B))))

theorem two_sides (hs : Mirror K.H.weight K.V.weight)
    (hb : Bound (face K.H.weight K.V.weight m k) t R e)
    (hc : Cup.Focus (face K.H.weight K.V.weight m k) t R e κ)
    (hn : 0 < m+k) (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (hz : |z| ≤ B) (q : ℕ) (p : Label h w) (s : Bool) :
    mass univ q (fun S => fee K A U V B z m k S p true s) +
      mass univ q (fun S => fee K A U V B z m k S p false (!s)) ≤
      (Fintype.card (Label h w)).choose q * unit m k B t e κ := by
  have ht := hb.slope
  obtain ⟨r,_,he⟩ := hc.2
  have hk := (exp_pos _).le.trans he
  refine (add_le_add (fee_sum hs hb hc hn hr q p true s)
    (fee_sum hs hb hc hn hr q p false (!s))).trans ?_
  simp only [wind,if_true,Bool.false_eq_true,if_false,← mul_add]
  unfold unit
  rw [← mul_assoc _ _ (1 + _)]
  exact mul_le_mul_of_nonneg_left (damping (by positivity) hz) (by unfold Cup.factor; positivity)

end Gale

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Gale.two_sides
