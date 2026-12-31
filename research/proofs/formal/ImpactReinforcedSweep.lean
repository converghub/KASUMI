import ImpactReinforcedProfile

/-! Varying the incoming normal Mach while holding the drive, gas
exponent and upstream solid fixed sweeps exactly the open compression
interval of specific volumes. The laboratory setting is independent. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig minStretch)
open Crossing (Params)

theorem stretch_target (p : Fluid) {J : ℝ} (h : J ∈ Ioo (minStretch p) 1) :
    ∃ δ > 0, (p.r δ)⁻¹ = J := by
  have hg : 0 < p.g.γ + 1 := by linarith only [p.g.exponent]
  have hu := (div_lt_iff₀ hg).mp h.1
  have hd : 0 < 1 - p.B*(1-J) := by
    unfold Fluid.B
    linarith only [hu]
  let δ := p.A*(1-J)/(1 - p.B*(1-J))
  have hp : 0 < δ := div_pos (mul_pos p.A_pos (sub_pos.mpr h.2)) hd
  have he : δ * (1 - p.B*(1-J)) = p.A*(1-J) := div_mul_cancel₀ _ hd.ne'
  refine ⟨δ,hp,?_⟩
  rw [Fluid.r,inv_div,div_eq_iff (p.K_pos hp.le).ne']
  unfold Fluid.K
  linarith only [he]

theorem fill_eq (p : Fluid) (a : Params) (hp : p.p = (Crossing.up a).p) :
    Rail.fill a p.g p.density = p := by
  cases p
  simp only [Rail.fill]
  congr
  exact hp.symm

variable (r : Rig) (M : ℝ)

def SameSweep (q : Rig) := Family r q ∧ q.p.γ = r.p.γ ∧ q.D = M-q.p.M

theorem sweep_jump {δ : ℝ} (hd : 0 < δ) :
    ∃ q, SameSweep r M q ∧ q.o.d = δ := by
  let N := Real.sqrt (1 + δ*(r.p.γ+1)/2)
  have hm : 1 < 1 + δ*(r.p.γ+1)/2 :=
    lt_add_of_pos_right _ (half_pos (mul_pos hd (by linarith only [r.p.exponent])))
  have hN : 1 < N := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hm
  let a : Params := ⟨r.p.γ,N,r.p.exponent,hN⟩
  let p := r.material true
  let q := Rail.build r.d a (M-N) p.g p.density
  have hq : q.material true = p := fill_eq p a ((r.fits true).pressure.trans r.pressure)
  refine ⟨q,⟨⟨rfl,hq⟩,rfl,rfl⟩,?_⟩
  change 1 / r.p.γ + 2*(N^2-1)/(r.p.γ+1) - 1 / r.p.γ = δ
  rw [add_sub_cancel_left,show N^2 = 1 + δ*(r.p.γ+1)/2 from
    Real.sq_sqrt (zero_le_one.trans hm.le),add_sub_cancel_left]
  have hp : 0 < r.p.γ + 1 := by linarith only [r.p.exponent]
  field_simp

def swept := {τ | ∃ q, SameSweep r M q ∧ site q true = τ}

def lowest := (r.material true).ρ⁻¹ * minStretch (r.material true)

theorem site_family {q : Rig} (hq : Family r q) (j : Bool) :
    site q j = (r.material true).ρ⁻¹ * Rail.stretchJ q j := by
  rw [←point_site,←(q.fits true).density,hq.2]

theorem swept_eq : swept r M = Ioo (lowest r) (site r false) := by
  let p := r.material true
  have hρ := inv_pos.mpr p.density
  ext τ
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hj := Rail.stretch_compressed (q.material true) q.o.rise
    rw [(q.fits true).r,hq.1.2] at hj
    rw [site_family r hq.1]
    exact ⟨mul_lt_mul_of_pos_left hj.1 hρ,mul_lt_of_lt_one_right hρ hj.2⟩
  intro ht
  let J := τ / p.ρ⁻¹
  have hj : J ∈ Ioo (minStretch p) 1 :=
    ⟨(lt_div_iff₀' hρ).mpr ht.1,(div_lt_one hρ).mpr ht.2⟩
  obtain ⟨δ,hd,he⟩ := stretch_target p hj
  obtain ⟨q,hq,hδ⟩ := sweep_jump r M hd
  refine ⟨q,hq,?_⟩
  rw [site_family r hq.1]
  change p.ρ⁻¹ * q.o.r⁻¹ = τ
  rw [←(q.fits true).r,hq.1.2,hδ,he]
  exact mul_div_cancel₀ _ hρ.ne'

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.stretch_target
#print axioms Kasumi.Impact.Atlas.Reinforced.fill_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.sweep_jump
#print axioms Kasumi.Impact.Atlas.Reinforced.site_family
#print axioms Kasumi.Impact.Atlas.Reinforced.swept_eq
