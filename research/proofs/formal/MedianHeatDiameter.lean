import MedianHeatDecision
import MedianHeatPeak

/-! A common noisy median bounds the reciprocal diameter by the peak at the largest allowed median separation. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def total (c : ℝ) (U : List ℝ) := testSum U (fun x => pole (c+x))

theorem parameter_gap (c x q b s : ℝ) :
    gap (c+x) q b s=
      total c [x,x+q+b*s,x+(1-b)*q+s]-total c [x+(1-b)*q,x+b*s,x+q+s] := by
  simp only [gap,fall,total,testSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [show c+x+b*s+q=c+(x+q+b*s) by ring,
    show c+x+(1-b)*q+s+b*q=c+(x+q+s) by ring]
  simp only [add_assoc,add_zero]
  ring

theorem ordered_bound (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2))
    (hu : Trace a e d v x t z) (hv : Trace a e d v y u w)
    (ht : u≤t) (he : t-u≤2*d) (hr : q=reach d) :
    |total c [x,t,z]-total c [y,u,w]|≤peak c q := by
  have h₁ := hu.total.trans hv.total.symm
  have h₂ := hu.square.trans hv.square.symm
  rcases ht.eq_or_lt with hh|hh
  · obtain ⟨hl,hg⟩ := outside hu.first hu.last hv.first hv.last h₁ h₂ ht
    have h₃ : x=y := by linarith only [h₁,hh,hl,hg]
    have h₄ : z=w := by linarith only [h₁,hh,hl,hg]
    rw [h₃,h₄,hh,sub_self,abs_zero]
    exact peak_nonneg hc hq
  obtain ⟨b,s,hb,hb₁,hs,hy,hw,hz,hu₁,ht₁⟩ :=
    parameter hu.first hu.last hv.first hv.last h₁ h₂ hh
  have hp := sub_nonneg.mpr ht
  have hm : t-u≤q := by rw [hr,reach];exact le_min he (by linarith only [hs,hu.lo,hw,hv.hi])
  obtain ⟨hl,hg⟩ := fill hc hp ⟨hb,hb₁⟩ (hp.trans hs) hu.lo (hw.symm.trans_le hv.hi)
  have hgap := parameter_gap c x (t-u) b s
  rw [←hz,←hy,←hw,←hu₁,←ht₁] at hgap
  rw [←hgap,abs_of_nonneg hl]
  exact hg.trans ((fixed_optimum hc ⟨hp,hm.trans hq.2⟩ ⟨hb,hb₁⟩).trans (peak_mono hc hp hm hq.2))

theorem trace_bound (hc : 0<c) (hu : Trace a e d v x t z) (hv : Trace a e d v y u w) :
    |total c [x,t,z]-total c [y,u,w]|≤peak c (reach d) := by
  obtain ⟨h₀,h₁,_⟩ := reach_bounds ((abs_nonneg _).trans hu.noisy)
  have hh := abs_le.mp (trace_diam hu hv).2.1
  rcases le_total u t with h|h
  · exact ordered_bound hc ⟨h₀,h₁⟩ hu hv h hh.2 rfl
  rw [abs_sub_comm]
  exact ordered_bound hc ⟨h₀,h₁⟩ hv hu h (by linarith only [hh.1]) rfl

theorem diameter (hc : 0<c) (hu : Carries d U v) (hv : Carries d V v)
    (h₁ : powers U 1=powers V 1) (h₂ : powers U 2=powers V 2) :
    |total c U-total c V|≤peak c (reach d) := by
  obtain ⟨x,t,z,hx,he⟩ := trace hu
  obtain ⟨y,u,w,hy,hf⟩ := trace hv
  rw [h₁,h₂] at hx
  have hz : total c [x,t,z]=total c U := (he.map (fun x => pole (c+x))).sum_eq
  have hw : total c [y,u,w]=total c V := (hf.map (fun x => pole (c+x))).sum_eq
  rw [←hz,←hw]
  exact trace_bound hc hx hy

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.parameter_gap
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ordered_bound
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.trace_bound
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.diameter
