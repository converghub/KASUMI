import SimplexOutletGraph

/-! A computable interval for total backflow at the exact discrete
pressure. The center uses signed discharge balance. Its radius includes
one global energy allowance and the distance of the issued rates from
the midpoint of the feasible and pressure-iterate rates. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p : C → ℝ}

def outletOffset {F : Type} (s : Finset F) (t w : F → ℝ) :=
  (∑ f ∈ s, (t f - w f)) / 2

def outletRadius {F : Type} (s : Finset F) (t Q w : F → ℝ) (b : ℝ) :=
  ((∑ f ∈ s, |t f + Q f - 2*w f|) + b) / 4

theorem centered_face {P Q t w a c : ℝ} (h : |2*(a-c) + (P-w)| ≤ |P-w|) :
    |4*(a-c) + 2*(P-w)| ≤ |t+Q-2*w| + |2*P-t-Q| := by
  rw [show 4*(a-c)+2*(P-w) = 2*(2*(a-c)+(P-w)) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [show 2*|P-w| = |2*(P-w)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)],
    show 2*(P-w) = (t+Q-2*w)+(2*P-t-Q) by ring]
  exact abs_add_le _ _

theorem centered_total {F : Type} (s : Finset F) (P Q t w a c : F → ℝ)
    {b : ℝ} (he : ∑ f ∈ s, P f = ∑ f ∈ s, t f)
    (hb : ∑ f ∈ s, |2*P f-t f-Q f| ≤ b)
    (h : ∀ f ∈ s, |2*(a f-c f) + (P f-w f)| ≤ |P f-w f|) :
    |(∑ f ∈ s, a f) - (∑ f ∈ s, c f) + outletOffset s t w| ≤
      outletRadius s t Q w b := by
  have ht := (abs_sum_le_sum_abs (fun f => 4*(a f-c f)+2*(P f-w f)) s).trans
    (sum_le_sum (fun f hf => centered_face (Q := Q f) (t := t f) (h f hf)))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,he,
    sum_add_distrib] at ht
  rw [outletOffset,outletRadius,sum_sub_distrib,le_div_iff₀ (by norm_num),
    ← abs_of_pos (by norm_num : (0:ℝ) < 4),← abs_mul]
  apply le_trans _ (ht.trans (add_le_add le_rfl hb))
  apply le_of_eq
  congr 1
  ring

theorem centered_projection (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) (q : C → ℝ)
    {b : ℝ} (h₀ : 0 ≤ b)
    (hb : (∑ z ∈ outlets π W, W z) * effort π W (t-projected π W r q) ≤ b^2)
    (w a c : Occurrence C I → ℝ)
    (h : ∀ z ∈ outlets π W,
      |2*(a z-c z) + (projected π W r p z-w z)| ≤ |projected π W r p z-w z|) :
    |(∑ z ∈ outlets π W, a z) - (∑ z ∈ outlets π W, c z) +
      outletOffset (outlets π W) t w| ≤
      outletRadius (outlets π W) t (projected π W r q) w b :=
  centered_total _ _ _ _ _ _ _
    (common_discharge g (projected_feasible g hr hp) ht) (outlet_sphere g hr hp ht q h₀ hb) h

theorem midpoint_radius {F : Type} (s : Finset F) (t Q : F → ℝ) (b : ℝ) :
    outletRadius s t Q (fun f => (t f + Q f)/2) b = b/4 := by
  have h (f : F) : t f + Q f - 2*((t f + Q f)/2) = 0 := by ring
  simp [outletRadius,h]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.centered_face
#print axioms Kasumi.Simplex.centered_total
#print axioms Kasumi.Simplex.centered_projection
#print axioms Kasumi.Simplex.midpoint_radius
