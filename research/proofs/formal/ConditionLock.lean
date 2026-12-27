import ConditionSurvivors
import ConditionBend

/-! A two-box equality certificate. Each endpoint is uniquely isolated in its own retained barriers. A single common root in the upper box then transports the lower endpoint by the rational map. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}
variable {t a b : ℚ} {J : Box ℚ} {C : ℕ → Box ℚ}

def contact (t : ℚ) (ps qs : List Pol) (I J : Box ℚ) : Bool :=
  let A := hull t I J
  let P := keep A ps
  let U := keep J qs
  uniqueAll A P && uniqueAll J U && meet J (P.map (pull t) ++ U)

theorem contact_sound (ht : 0≤t) (h₀ : 0≤J.1) (hl : l∈interval I) (hu : u∈interval J)
    (hp : Hit ps l) (hq : Hit qs u) (hc : contact t ps qs I J=true) :
    l=bend (t:ℝ) u := by
  simp only [contact,Bool.and_eq_true] at hc
  obtain ⟨⟨hA,hB⟩,hw⟩ := hc
  obtain ⟨z,hz,he⟩ := meet_sound (box_order hu) hw
  obtain ⟨hP,hU⟩ := (append_zeros ..).mp he
  have hz₀ : (0:ℝ)≤z := (show (0:ℝ)≤J.1 by exact_mod_cast h₀).trans hz.1
  rw [unique_at hu hq hB hz hU]
  exact unique_at (hull_left t J hl) hp hA (hull_right ht h₀ I hz)
    ((pulled_zeros ht hz₀).mp hP)

theorem bend_tends {f : ℕ → ℝ} (ht : 0≤t) (hu : 0≤u) (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun i => bend (t:ℝ) (f i)) atTop (𝓝 (bend (t:ℝ) u)) :=
  hf.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hf)) (by positivity)

theorem hull_focus (ht : 0≤t) (hu : 0≤u) (hB : Focus B (bend (t:ℝ) u))
    (hC : Focus C u) : Focus (fun k => hull t (B k) (C k)) (bend (t:ℝ) u) := by
  refine ⟨fun k => hull_left t _ (hB.covers k),?_⟩
  have h₁ := hB.to_left.min (bend_tends ht hu hC.to_left)
  have h₂ := hB.to_right.max (bend_tends ht hu hC.to_right)
  have h : Tendsto (fun k => (width (hull t (B k) (C k)):ℝ)) atTop (𝓝 0) := by
    simpa [width,hull,bend_cast] using h₂.sub h₁
  exact fun δ hδ => h.eventually_lt_const hδ

theorem contact_stable (ht : 0≤t) (hu : 0≤u) (hp : Clean ps) (hq : Clean qs)
    (hB : Focus B (bend (t:ℝ) u)) (hC : Focus C u) :
    ∀ᶠ k in atTop, contact t ps qs (B k) (C k)=true := by
  have hA := hull_focus ht hu hB hC
  obtain ⟨P,hP,hs,h₁⟩ := keep_stable hA ps
  obtain ⟨U,hU,hd,h₂⟩ := keep_stable hC qs
  have hv : Zeros (P.map (pull t) ++ U) u :=
    (append_zeros ..).mpr ⟨(pulled_zeros ht hu).mpr hP,hU⟩
  have hk : Clean P := fun p h => hp p (hs h)
  have hl : Clean U := fun p h => hq p (hd h)
  filter_upwards [h₁,h₂,unique_stable hA hk hP,unique_stable hC hl hU,meet_finds hC hv]
    with k he hf hg hh hi
  simp [contact,he,hf,hg,hh,hi]

end Kasumi.Condition
#print axioms Kasumi.Condition.contact_sound
#print axioms Kasumi.Condition.bend_tends
#print axioms Kasumi.Condition.hull_focus
#print axioms Kasumi.Condition.contact_stable
