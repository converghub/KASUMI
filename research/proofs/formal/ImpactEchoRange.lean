import ImpactEchoReceiver
import ImpactEchoDensity

/-! Exact spectrum of ambiguous pressure ratios in a two-interface
experiment. The liquid equation of state may be prescribed in advance. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def Ambiguous (A : StiffPhase.EOS) (r : ℝ) :=
  ∃ o : Shot, ∃ a b R : Fluid, Fits o a ∧ Fits o b ∧ a.heat o.d < b.heat o.d ∧
    0 < o.p ∧ R.p = o.p ∧ R.g = A ∧ R.load.Z o.d ≠ o.Z ∧
    (incident o a).star R.load = r*o.d ∧ (incident o b).star R.load = r*o.d ∧
    (∀ L : Load, read o a R L = read o b R L) ∧
    ((incident o b).out R.load).ρ < ((incident o a).out R.load).ρ

theorem prescribe_receiver (o : Shot) (hp : 0 < o.p) (A : StiffPhase.EOS)
    {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    ∃ R : Fluid, R.p = o.p ∧ R.g = A ∧ R.load.v x = v := by
  let R : Fluid := ⟨A,1,o.p,zero_lt_one,add_pos_of_pos_of_nonneg hp A.stiff⟩
  have hr := required_pos R hx hv
  exact ⟨receiver R _ hr,rfl,rfl,(loading R hx hv hr).mpr rfl⟩

theorem ambiguity_range (A : StiffPhase.EOS) : {r | Ambiguous A r} = Ioo 0 (1/4) := by
  ext r
  constructor
  · rintro ⟨o,a,b,R,ha,hb,hh,_,_,_,hn,hx,hy,_⟩
    have hpos := (incident o a).star_pos R.load
    rw [hx] at hpos
    refine ⟨pos_of_mul_pos_left hpos o.rise.le,?_⟩
    apply lt_of_not_ge
    intro hr
    have hm : o.d/4 ≤ (incident o a).star R.load := by
      rw [hx]
      linarith only [mul_le_mul_of_nonneg_right hr o.rise.le]
    have h := decisive_pressure ha hb R.load hn hm (hx.trans hy.symm)
    exact hh.ne ((ha.heat_iff hb).mpr h)
  intro hr
  obtain ⟨o,a,b,hp,ha,hb,hg,he⟩ := realize_fraction hr
  have hd := mul_pos hr.1 o.rise
  have hv : r*o.d < o.d := mul_lt_of_lt_one_left o.rise (by linarith [hr.2])
  obtain ⟨R,hR,hs,hy⟩ := prescribe_receiver o hp A hd
    ((piston_pos o).trans_le (reduces ha hd.le hv.le))
  have h₁ := (transmitted R.load hd.le).mpr hy
  have h₂ := (transmitted R.load hd.le).mpr (hy.trans he)
  have hn : R.load.Z o.d ≠ o.Z := by
    intro e
    have hm : (incident o a).star R.load = o.d :=
      ((incident o a).matched R.load).mpr (e.trans ha.Z.symm)
    exact hv.ne (h₁.symm.trans hm)
  have hu := h₁.trans h₂.symm
  exact ⟨o,a,b,R,ha,hb,ha.heat_strict hb hg,hp,hR,hs,hn,h₁,h₂,
    fun L => (read_iff _ _ _ _ L).mpr hu,density_strict ha hb hg R.load hn hu⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.prescribe_receiver
#print axioms Kasumi.Impact.Echo.ambiguity_range
