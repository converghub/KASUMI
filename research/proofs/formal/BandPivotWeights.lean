import BandPivotScheme

/-! Positive total storage and positive scaling suffice. No uniform lower
bound on the storage per cell and no upper bound on density are needed. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable {ι : Type*} [Fintype ι]

def DiagonalLaw (P : Scheme (ι → ℝ)) (s c : ι → ℝ) : Prop :=
  (∀ i, P.e i=1) ∧ (∀ v, P.m (P.S v)=∑ i, s i * v i) ∧ (∀ v i, P.C v i=c i*v i)

variable {Q : Scheme (ι → ℝ)} {s k : ι → ℝ}

theorem totals (hq : DiagonalLaw Q s k) :
    Q.mass = ∑ i, s i ∧ Q.alpha = ∑ i, s i*k i := by
  rcases hq with ⟨he,hm,hc⟩
  simp only [Scheme.mass,Scheme.alpha,Scheme.eta,Scheme.chi,LinearMap.comp_apply,hm,hc,he,mul_one]
  exact ⟨trivial,trivial⟩

theorem positive_totals (hq : DiagonalLaw Q s k) (hs : ∀ i, 0≤s i)
    (hp : ∃ i, 0<s i) (hk : ∀ i, 0<k i) : 0<Q.mass ∧ 0<Q.alpha := by
  obtain ⟨i,hi⟩ := hp
  rw [(totals hq).1,(totals hq).2]
  exact ⟨Finset.sum_pos' (fun j _ => hs j) ⟨i,Finset.mem_univ _,hi⟩,
    Finset.sum_pos' (fun j _ => mul_nonneg (hs j) (hk j).le)
      ⟨i,Finset.mem_univ _,mul_pos hi (hk i)⟩⟩

theorem peak_bound (hq : DiagonalLaw Q s k) (hs : ∀ i, 0≤s i)
    (hk : ∀ i, 0<k i) (hb : ∀ i, Q.h i ≤ β) :
    Q.mass ≤ Q.pivot β := by
  rw [pivot_response]
  obtain ⟨he,hm,hc⟩ := hq
  rw [le_sub_self_iff]
  simp only [Scheme.eta,LinearMap.comp_apply,hm,hc,Scheme.aux,Pi.sub_apply,Pi.smul_apply,
    he,smul_eq_mul,mul_one]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hs i)
    (mul_nonpos_of_nonneg_of_nonpos (hk i).le (sub_nonpos.mpr (hb i)))

variable [Nonempty ι]

def peak (Q : Scheme (ι → ℝ)) := max 0 (Finset.univ.sup' Finset.univ_nonempty Q.h)

theorem peak_safe (hq : DiagonalLaw Q s k) (hs : ∀ i, 0≤s i) (hk : ∀ i, 0<k i) :
    0≤peak Q ∧ Q.mass ≤ Q.pivot (peak Q) :=
  ⟨le_max_left ..,peak_bound hq hs hk
    (fun i => (Finset.le_sup' Q.h (Finset.mem_univ i)).trans (le_max_right ..))⟩

theorem peak_vs_least (hq : DiagonalLaw Q s k) (hs : ∀ i, 0≤s i)
    (hp : ∃ i, 0<s i) (hk : ∀ i, 0<k i) : Q.shift 1 ≤ peak Q := by
  rw [pivot_characterization Q (positive_totals hq hs hp hk).2,one_mul]
  exact peak_safe hq hs hk

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.totals
#print axioms Kasumi.BandPivot.positive_totals
#print axioms Kasumi.BandPivot.peak_bound
#print axioms Kasumi.BandPivot.peak_safe
#print axioms Kasumi.BandPivot.peak_vs_least
