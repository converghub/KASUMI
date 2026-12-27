import SlipLink

/-! Irreversible energy flux for the three shear layers. Both states use
effective pressure. Evaluating the isentrope at the downstream density
cancels the stiffening and reference energies separately in each phase. -/
noncomputable section
namespace Kasumi.SlipHeat
open SlipShock SlipLink
attribute [local simp] SlipShock.final_coord

theorem isentrope (a b : Jump.Gas) :
    HeatSplit.lift 2 a 0 b.ρ = a.p / a.ρ * (b.ρ / a.ρ) := by
  rw [HeatSplit.lift, Jump.Gas.s, add_zero, Real.exp_add, Real.exp_sub,
    two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_log a.pressure,
    Real.exp_log a.density, Real.exp_log b.density]
  have ha := a.density
  have hb := b.density
  norm_num
  field_simp
  ring

theorem quadratic {B : Type*} [Fintype B] {G : StiffPhase.EOS}
    {ν : B → ℝ} {D : ℝ} {a b : NormalTrace.State B} (hg : G.γ = 2)
    (h : FrontHeat.Admissible G ν D a b) (hp : a.p < b.p) :
    FrontHeat.shockBoth G ν D a b =
      NormalTrace.j ν D a * (b.p / b.ρ - a.p / a.ρ * (b.ρ / a.ρ)) := by
  obtain ⟨_,hh⟩ := NormalTrace.reduce ν h.2.1 (FrontHeat.equivalent.mp h.1) hp
  have he := (StiffPhase.equivalent G _ _ _).mpr hh
  obtain ⟨_,_,_,hs,_,_⟩ := StiffPhase.shock G _ _ _ he (sub_lt_sub_right hp _)
  rw [FrontHeat.shockBoth, if_pos hp.le, FrontHeat.shock, StiffPhase.irreversible,
    ← hs, StiffPhase.at_state, StiffPhase.e, StiffPhase.lift, zero_div, hg, isentrope]
  norm_num [HeatSplit.e, NormalTrace.localState]

variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D c z : ℝ)
    (hz : 0 < z) (hz' : z < 1)
include hz hz'

theorem phase (i : I) :
    FrontHeat.shockBoth (g L hL i) (n D).ν D (q 1 D c z 0 i) (q (-1) D c z 0 i) =
      j i * (2*z^3/(2-z)) := by
  have hlo : 0 < z-0 := by simpa
  have hhi : z-0 < 1 := by simpa
  have hj : NormalTrace.j (n D).ν D (q 1 D c z 0 i) = j i :=
    (fluxes L hL D c z 0 (.inl rfl) hlo hhi i).1.trans
      (mass (u_range (.inl rfl) hlo hhi).1.ne' i)
  obtain ⟨ha,hp,_⟩ := unpack D c z 0 (r:=1) (.inl rfl) hlo hhi i
  obtain ⟨hb,hq,_⟩ := unpack D c z 0 (r:=-1) (.inr rfl) hlo hhi i
  rw [quadratic rfl (admissible L hL D c z hz hz' i) (steep D c z hz hz' i),
    hj,ha,hp,hb,hq,sub_zero]
  change j i * (T (-1) z i - T 1 z i * (rho (-1) z i / rho 1 z i)) = _
  have hjp := j_pos i
  have hden : 0 < 2-z := by linarith
  rw [temp,temp,rho,rho,div_div_eq_mul_div]
  simp only [u, neg_one_mul, one_mul, ← sub_eq_add_neg]
  field_simp
  ring

theorem total :
    (∑ i, FrontHeat.shockBoth (g L hL i) (n D).ν D (q 1 D c z 0 i) (q (-1) D c z 0 i)) =
      8*z^3/(2-z) := by
  simp [phase L hL D c z hz hz',Fin.sum_univ_three,j]
  ring

omit hz hz' in
theorem strict : StrictMonoOn (fun t : ℝ => 8*t^3/(2-t)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hx' := hx.1
  have hy' := hy.1
  have hden : 0 < 2-y := by linarith [hy.2]
  have hnum : 8*x^3 < 8*y^3 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx'.le (by norm_num)) (by norm_num)
  exact (div_lt_div_of_pos_right hnum (by linarith : 0 < 2-x)).trans_le
    (div_le_div_of_nonneg_left (by positivity) hden (by linarith))

omit hz hz' in
/-- Effective pressure ratio, independent of the phase mass flux. -/
theorem ratio (i : I) : eff (-1) z i / eff 1 z i = (1+z)/(1-z) := by
  rw [eff, eff, mul_div_mul_left _ _ (j_pos i).ne']
  unfold u
  congr 1 <;> ring

theorem ratio_order {y : ℝ} (hy : 0 < y) (hy' : y < 1) (i l : I) :
    8*z^3/(2-z) < 8*y^3/(2-y) ↔
      eff (-1) z i / eff 1 z i < eff (-1) y l / eff 1 y l := by
  rw [strict.lt_iff_lt (a:=z) (b:=y) ⟨hz,hz'⟩ ⟨hy,hy'⟩, ratio z i,
    ratio y l, div_lt_div_iff₀ (sub_pos.mpr hz') (sub_pos.mpr hy')]
  constructor <;> intro h <;> linarith only [h]

theorem normal_order {y : ℝ} (hy : 0 < y) (hy' : y < 1) (i l : I) :
    8*z^3/(2-z) < 8*y^3/(2-y) ↔ rel2 1 z i < rel2 1 y l := by
  rw [strict.lt_iff_lt (a:=z) (b:=y) ⟨hz,hz'⟩ ⟨hy,hy'⟩, relative (.inl rfl) hz hz',
    relative (.inl rfl) hy hy', u, u,
    div_lt_div_iff₀ (by linarith only [hz']) (by linarith only [hy'])]
  constructor <;> intro h <;> linarith only [h]

end Kasumi.SlipHeat
#print axioms Kasumi.SlipHeat.isentrope
#print axioms Kasumi.SlipHeat.quadratic
#print axioms Kasumi.SlipHeat.phase
#print axioms Kasumi.SlipHeat.total
#print axioms Kasumi.SlipHeat.strict
#print axioms Kasumi.SlipHeat.ratio
#print axioms Kasumi.SlipHeat.ratio_order
#print axioms Kasumi.SlipHeat.normal_order
