import ImpactEntropicLogMean

/-! A uniform logarithmic comparison of irreversible heat and
entropy-production fluxes with the downstream gas temperature.
The heat per unit entropy produced is a logarithmic mean. Its
variation lies strictly between half and all of the variation
of the hotter temperature on the logarithmic scale. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Real

def hot (o : Shot) (a : Fluid) := temperature (a.post o.d o.rise.le)
def meanLog (o : Shot) (a : Fluid) := log (a.heat o.d)-log (a.production o.d)

variable {a b : Fluid} {o : Shot}

theorem hot_positive (o : Shot) (a : Fluid) : 0 < hot o a := temperature_pos _

theorem hot_scale (o : Shot) (a : Fluid) : a.scale o.d = a.Z o.d * a.g.cv * hot o a := by
  have hc := a.g.capacity
  have hr := a.density
  have hg := sub_pos.mpr a.g.exponent
  have hu := a.r_pos o.rise.le
  rw [Fluid.scale,Fluid.level,Fluid.s,hot,temperature,a.post_P]
  dsimp only [Fluid.post]
  field_simp
  ring

theorem hot_log (ha : Fits o a) :
    log (hot o a) = log o.θ + (a.g.γ-1)*log o.r + a.σ o.d := by
  have ht : a.τ o.d = o.r * (hot o a/o.θ) := by
    rw [hot,sub_eq_iff_eq_add.mp ha.temperature_ratio,Fluid.τ,add_div,div_self a.P_pos.ne']
    ring
  rw [Fluid.σ,Jump.entropy,a.ratio o.rise.le,ha.r,ht,
    Real.log_mul (zero_lt_one.trans o.r_gt).ne' (div_pos (hot_positive o a) o.warm).ne',
    Real.log_div (hot_positive o a).ne' o.warm.ne']
  ring

theorem mean_formula (o : Shot) (a : Fluid) :
    meanLog o a = log (hot o a) + adjustment (a.σ o.d) := by
  have hp := mul_pos (a.Z_pos o.rise.le) a.g.capacity
  have hs := a.σ_pos o.rise
  have hn := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  rw [meanLog,Fluid.heat,hot_scale,Fluid.production,adjustment,
    log_mul (mul_pos hp (hot_positive o a)).ne' hn.ne',
    log_mul hp.ne' (hot_positive o a).ne',log_mul hp.ne' hs.ne']
  ring

theorem mean_order (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) :
    let t := log (hot o b)-log (hot o a)
    let h := meanLog o b-meanLog o a
    0 < t ∧ t+(b.g.γ-a.g.γ)*log o.r < 2*h ∧ h < t := by
  have hs := sigma_strict ha hb hg
  have hh := mul_pos (sub_pos.mpr hg) (log_pos o.r_gt)
  have ht := hot_log ha
  have hu := hot_log hb
  obtain ⟨h₁,h₂⟩ := adjustment_bounds (a.σ_pos o.rise) hs
  dsimp only
  rw [mean_formula,mean_formula]
  exact ⟨by linarith only [ht,hu,hh,hs],by linarith only [ht,hu,h₂],by linarith only [h₁]⟩

theorem mean_bounds (ha : Fits o a) (hb : Fits o b) (hn : a ≠ b) :
    let t := |log (hot o b)-log (hot o a)|
    let h := |meanLog o b-meanLog o a|
    t + |b.g.γ-a.g.γ| * log o.r < 2*h ∧ h < t := by
  have aux {u v : Fluid} (hu : Fits o u) (hv : Fits o v) (hg : u.g.γ < v.g.γ) :
      |log (hot o v)-log (hot o u)| + |v.g.γ-u.g.γ| * log o.r <
      2*|meanLog o v-meanLog o u| ∧
      |meanLog o v-meanLog o u| < |log (hot o v)-log (hot o u)| := by
    obtain ⟨ht,hl,hr⟩ := mean_order hu hv hg
    have hh := mul_pos (sub_pos.mpr hg) (log_pos o.r_gt)
    have hp : 0 < meanLog o v-meanLog o u := by linarith only [ht,hl,hh]
    rw [abs_of_pos ht,abs_of_pos (sub_pos.mpr hg),abs_of_pos hp]
    exact ⟨hl,hr⟩
  rcases lt_trichotomy a.g.γ b.g.γ with hg|hg|hg
  · exact aux ha hb hg
  · exact (hn (ha.unique hb hg)).elim
  dsimp only
  rw [abs_sub_comm,abs_sub_comm b.g.γ,abs_sub_comm (meanLog o b)]
  exact aux hb ha hg

theorem collision_bounds (ha : Fits o a) (hb : Fits o b) (hn : a ≠ b)
    (he : a.production o.d = b.production o.d) :
    let t := |log (hot o b)-log (hot o a)|
    let h := |log (b.heat o.d)-log (a.heat o.d)|
    t + |b.g.γ-a.g.γ| * log o.r < 2*h ∧ h < t := by
  simpa only [meanLog,he,sub_sub_sub_cancel_right] using mean_bounds ha hb hn

theorem log_stability (ha : Fits o a) (hb : Fits o b) :
    |log (b.heat o.d)-log (a.heat o.d)| ≤
    |log (b.production o.d)-log (a.production o.d)| + |log (hot o b)-log (hot o a)| := by
  by_cases he : a = b
  · subst b
    simp
  have h := (mean_bounds ha hb he).2.le
  have hi := abs_add_le (log (b.production o.d)-log (a.production o.d))
    (meanLog o b-meanLog o a)
  apply le_trans _ (hi.trans (add_le_add le_rfl h))
  apply le_of_eq
  congr 1
  unfold meanLog
  ring

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.hot_positive
#print axioms Kasumi.Impact.Entropic.hot_scale
#print axioms Kasumi.Impact.Entropic.hot_log
#print axioms Kasumi.Impact.Entropic.mean_formula
#print axioms Kasumi.Impact.Entropic.mean_order
#print axioms Kasumi.Impact.Entropic.mean_bounds
#print axioms Kasumi.Impact.Entropic.collision_bounds
#print axioms Kasumi.Impact.Entropic.log_stability
