import ImpactEchoDesign
import ImpactEchoSharp

/-! Fix the receiving EOS. Vary only its positive density. Exactly
two densities hide a prescribed gas pair from both pressure sensors. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b R : Fluid} {x v : ℝ}

def read (o : Shot) (a R : Fluid) (load : Load) :=
  ((incident o a).transmit R).star load

theorem read_iff (o : Shot) (a b R : Fluid) (load : Load) :
    read o a R load = read o b R load ↔
      (incident o a).star R.load = (incident o b).star R.load :=
  transfer_iff (i := (incident o a).transmit R) (j := (incident o b).transmit R) load rfl

def receiver (R : Fluid) (ρ : ℝ) (hr : 0 < ρ) : Fluid := {R with ρ := ρ, density := hr}
def required (R : Fluid) (x v : ℝ) := (x/v)^2 / R.K x

theorem required_pos (R : Fluid) (hx : 0 < x) (hv : 0 < v) :
    0 < required R x v :=
  div_pos (sq_pos_of_pos (div_pos hx hv)) (R.K_pos hx.le)

theorem loading (R : Fluid) (hx : 0 < x) (hv : 0 < v) {ρ : ℝ} (hr : 0 < ρ) :
    (receiver R ρ hr).load.v x = v ↔ ρ = required R x v := by
  let B := receiver R ρ hr
  have hp := R.K_pos hx.le
  have hz : B.Z x ^ 2 = ρ * R.K x := B.Z_sq hx.le
  have hZ := B.Z_pos hx.le
  rw [Fluid.load_v,Fluid.v,required,eq_div_iff hp.ne',div_eq_iff hZ.ne']
  constructor
  · intro h
    rw [←hz,show x/v = B.Z x from (div_eq_iff hv.ne').mpr (h.trans (mul_comm _ _))]
  intro h
  have hd : B.Z x = x/v :=
    (sq_eq_sq₀ hZ.le (div_pos hx hv).le).mp (hz.trans h)
  rw [show (receiver R ρ hr).Z x = x/v from hd,mul_div_cancel₀ _ hv.ne']

theorem piston_pos (o : Shot) : 0 < o.piston := div_pos o.rise o.Z_pos


theorem matching_density (R : Fluid) (o : Shot) {ρ : ℝ} (hr : 0 < ρ) :
    (receiver R ρ hr).load.Z o.d = o.Z ↔ ρ = required R o.d o.piston := by
  rw [←loading R o.rise (piston_pos o) hr,Load.v,Shot.piston]
  have hp := o.Z_pos
  have hc := (receiver R ρ hr).load.Z_pos o.rise.le
  rw [div_eq_div_iff hc.ne' hp.ne',mul_right_inj' o.rise.ne',eq_comm]

theorem density_lt (R : Fluid) (hx : 0 < x) (ht : x < o.d/4) (hv : o.piston ≤ v) :
    required R x v < required R o.d o.piston / 4 := by
  have hp := piston_pos o
  have hq := hp.trans_le hv
  have he : x * R.K o.d < o.d * R.K x := by
    rw [Fluid.K,Fluid.K]
    have hd : x < o.d := by linarith [o.rise]
    linear_combination (mul_lt_mul_of_pos_right hd R.A_pos)
  have hu := R.K_pos hx.le
  have hr := R.K_pos o.rise.le
  have hl : (x/v)^2 ≤ (x/o.piston)^2 :=
    pow_le_pow_left₀ (div_pos hx hq).le (div_le_div_of_nonneg_left hx.le hp hv) 2
  unfold required
  refine (div_le_div_of_nonneg_right hl hu.le).trans_lt ?_
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hm : 4*x^2*R.K o.d < o.d^2 * R.K x := by
    nlinarith only [mul_lt_mul_of_pos_left he hx,mul_lt_mul_of_pos_right ht (mul_pos o.rise hu)]
  linear_combination mul_lt_mul_of_pos_left hm (sq_pos_of_pos hp)

theorem two_densities (ha : Fits o a) (hb : Fits o b) (hne : a ≠ b) (R : Fluid) :
    ∃ ρ₁ ∈ Ioo 0 (required R o.d o.piston / 4),
    ∀ ρ, ∀ hr : 0 < ρ, ∀ L : Load,
      (read o a (receiver R ρ hr) L = read o b (receiver R ρ hr) L ↔
        ρ = required R o.d o.piston ∨ ρ = ρ₁) := by
  obtain ⟨t,ht,hu⟩ := observed ha hb hne
  have hp := reduces ha ht.1.le (by linarith [ht.2,o.rise])
  have hq := (piston_pos o).trans_le hp
  refine ⟨required R t (response o a t),⟨required_pos R ht.1 hq,density_lt R ht.1 ht.2 hp⟩,
    fun ρ hr L => ?_⟩
  rw [read_iff,hu,matching_density R o hr,loading R ht.1 hq hr]

theorem two_tests (ha : Fits o a) (hb : Fits o b) (R : Fluid)
    {ρ σ : ℝ} (hr : 0 < ρ) (hs : 0 < σ) (ht : ρ ≠ σ)
    (h₁ : ρ ≠ required R o.d o.piston) (h₂ : σ ≠ required R o.d o.piston) (L M : Load) :
    (read o a (receiver R ρ hr) L = read o b (receiver R ρ hr) L ∧
     read o a (receiver R σ hs) M = read o b (receiver R σ hs) M) ↔ a = b := by
  constructor
  · rintro ⟨u,v⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨r,_,m⟩ := two_densities ha hb h R
    exact ht ((((m ρ hr L).mp u).resolve_left h₁).trans (((m σ hs M).mp v).resolve_left h₂).symm)
  rintro rfl
  exact ⟨rfl,rfl⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.read_iff
#print axioms Kasumi.Impact.Echo.required_pos
#print axioms Kasumi.Impact.Echo.loading
#print axioms Kasumi.Impact.Echo.piston_pos
#print axioms Kasumi.Impact.Echo.matching_density
#print axioms Kasumi.Impact.Echo.density_lt
#print axioms Kasumi.Impact.Echo.two_densities
#print axioms Kasumi.Impact.Echo.two_tests
