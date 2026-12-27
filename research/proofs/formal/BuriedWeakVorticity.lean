import BuriedWeakCurlQuiet

/-! Strict amplification of the one-sided squared vorticity of the same Eulerian weak solution. The comparison concerns regular one-sided derivatives of velocity, not a surface curl distribution. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def sigmaSpin (m z : ℝ) := (deriv P.b z)^2 + m^2

def CurlLimit (i : I) (σ m : ℝ) :=
  let l := approach P (site ξ k.val) r (shock a (T.points.get k)) t u σ
  l.NeBot ∧ Tendsto (curlAt (eventState P T ξ) i) l (𝓝 (modelCurl P m u.2)) ∧
  Tendsto (spinAt (eventState P T ξ) i) l (𝓝 (sigmaSpin P m u.2))

def Amplified (i : I) :=
  let m₁ := P.α*upstream (T.points.get k)
  let m₂ := P.α*compressed (T.points.get k)
  CurlLimit P T ξ k r t u i 1 m₁ ∧ CurlLimit P T ξ k r t u i (-1) m₂ ∧
  0 < sigmaSpin P m₁ u.2 ∧ sigmaSpin P m₁ u.2 < sigmaSpin P m₂ u.2

theorem spin_limit {l : Filter Event} {F : Field4} (i : I) (m z : ℝ)
    (h : Tendsto (curlAt F i) l (𝓝 (modelCurl P m z))) :
    Tendsto (spinAt F i) l (𝓝 (sigmaSpin P m z)) := by
  have hc : Continuous (fun v : V → ℝ => ∑ j, (v j)^2) :=
    continuous_finset_sum _ fun j _ => (continuous_apply j).pow 2
  have he := (hc.tendsto (modelCurl P m z)).comp h
  unfold spinAt
  simpa [modelCurl,Fin.sum_univ_three,sigmaSpin,Function.comp_def] using he

theorem expected_spin (h : Admits a p) (ha : P.α ≠ 0) (z : ℝ) :
    0 < sigmaSpin P (P.α*upstream p) z ∧
    sigmaSpin P (P.α*upstream p) z < sigmaSpin P (P.α*compressed p) z := by
  have hm := rho_pre (strong h)
  have hh := compression (strong h)
  have hs := sq_pos_of_ne_zero ha
  unfold sigmaSpin
  simp only [mul_pow]
  have hu : upstream p^2 < compressed p^2 := by nlinarith only [hm,hh]
  exact ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hs (sq_pos_of_pos hm)),
    by linarith only [mul_lt_mul_of_pos_left hu hs]⟩

theorem vortex_shock (hc : ContDiff ℝ 1 P.b) (ha : P.α ≠ 0)
    (hr : r^2=1) (ht : t ∈ times a) (i : I) :
    Amplified P T ξ k r t u i := by
  have h := shock_sides P T ξ k r t u hr ht
  have hm := quiet_limit P T ξ k r _ t u _ _ _ _ _ i hc h.1
  have hi := quiet_limit P T ξ k r _ t u _ _ _ _ _ i hc h.2
  exact ⟨⟨genuine_side P _ r _ t u hr 1 (by norm_num),hi,spin_limit P i _ _ hi⟩,
    ⟨genuine_side P _ r _ t u hr (-1) (by norm_num),hm,spin_limit P i _ _ hm⟩,
    expected_spin P (ok T k) ha u.2⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.spin_limit
#print axioms Kasumi.BuriedWeak.expected_spin
#print axioms Kasumi.BuriedWeak.vortex_shock
