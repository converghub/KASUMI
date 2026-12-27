import FiniteWidthMeasurement

/-! A sharp error certificate. Repeating a single pair gives necessity, including the full additive surcharge whenever the lower errors can move independently. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {E : ℕ → ℝ}

theorem noisy_forces (hp : Lobe.admissible n p) (he : ∀ i≤n, 0≤E i)
    (h : Noisy n m d E p A) (hx : x∈Icc (0:ℝ) 1)
    (hy : y∈Icc (0:ℝ) 1) (hw : |x-y|≤d) :
    m*(p.eval x-p.eval y)+Lobe.surcharge n p E≤A := by
  rw [←replica_loss hp]
  exact (le_abs_self _).trans (h _ _ _ List.length_replicate (replica m hx hy hw)
    (shift_valid he p _))

theorem noisy_iff (hp : Lobe.admissible n p) (hm : 0<m) (he : ∀ i≤n, 0≤E i) :
    Noisy n m d E p A ↔ Budget p 1 d ((A-Lobe.surcharge n p E)/m) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  constructor
  · intro h x y hx hxy hy hw
    have hu : x∈Icc (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
    have hv : y∈Icc (0:ℝ) 1 := ⟨hx.trans hxy,hy⟩
    have he' : |y-x|≤d := by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hh := noisy_forces hp he h hv hu he'
    rw [abs_sub_comm] at he'
    have hi := noisy_forces hp he h hu hv he'
    rw [le_div_iff₀' hm',←abs_of_pos hm',←abs_mul,abs_le]
    constructor <;> linarith only [hh,hi]
  intro h U V H hu hd hk
  have hh := paid hp h hd hk
  rwa [hu,mul_div_cancel₀ _ hm'.ne',sub_add_cancel] at hh

theorem exact_box (hp : Lobe.admissible n p) (hm : 0<m) (he : ∀ i≤n, 0≤E i) :
    Noisy n m d E p (m*B+Lobe.surcharge n p E) ↔ Budget p 1 d B := by
  rw [noisy_iff hp hm he,add_sub_cancel_right]
  simp [hm.ne']

theorem cost_iff (hp : Lobe.admissible n p) (hm : 0<m) :
    Noisy n m d (fun _ => 0) p (m*B) ↔ Budget p 1 d B := by
  simpa [Lobe.surcharge] using exact_box (B:=B) (d:=d) hp hm
    (E:=fun _ => 0) (fun _ _ => le_rfl)

theorem optimal_sum (hn : 1≤n) (hm : 0<m) (hd : Eligible n d) :
    IsLeast {A : ℝ | ∃ p, Lobe.admissible n p ∧ Noisy n m d (fun _ => 0) p A}
      (m*amount n d) := by
  have hp := design_monic hn hd.1
  refine ⟨⟨_,hp,(cost_iff hp hm).mpr ((designed_iff hn hd.1).mpr hd)⟩,?_⟩
  rintro A ⟨q,hq,ha⟩
  have hb := (noisy_iff hq hm (fun _ _ => le_rfl)).mp ha
  simp only [Lobe.surcharge,mul_zero,Finset.sum_const_zero,sub_zero] at hb
  exact (le_div_iff₀' (by positivity : 0<(m:ℝ))).mp (floor_bound hn hd.1 ⟨_,hq,hb⟩)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.noisy_forces
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.noisy_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.exact_box
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cost_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.optimal_sum
