import ImpactAdaptiveSplit

/-! The signed multiplier test for an arbitrary affine displacement of the readings, including empty sets of readings and zero uncertainty radii. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]


variable [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → (J → K) →ₗ[K] K} {L : (J → K) →ₗ[K] K}
variable {b e w : I → K} {B : K}

def LinearRule (A : I → (J → K) →ₗ[K] K) (L : (J → K) →ₗ[K] K) (w : I → K) :=
  ∀ x, L x = ∑ i, w i * A i x

omit [Fintype J] in
theorem charge_bound (h : LinearRule A L w) (x : J → K)
    (hx : ∀ i, |A i x-b i| ≤ e i) :
    |L x-pair w b| ≤ ∑ i, |w i| * e i := by
  rw [h x,pair,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

theorem shifted (hb : ∀ i, |b i| ≤ e i) :
    (∀ x, (∀ i, |A i x-b i| ≤ e i) → L x ≤ B) ↔
    ∃ w, LinearRule A L w ∧ pair w b + ∑ i, |w i| * e i ≤ B := by
  constructor
  · intro h
    have hf : Outer (columns A) (columns A) b e 0 := by
      refine outer_iff.mpr ⟨0,fun j => ⟨le_rfl,fun hj => hj⟩,diagonal.mpr fun i => ?_⟩
      simpa [act] using hb i
    obtain ⟨w,hw,hp⟩ := (Price.upper_iff (u:=directions L) (B:=B) (fun _ _ => le_rfl)
      (fun i => (abs_nonneg _).trans (hb i)) (fun _ => le_rfl) hf).mp (by
        intro x _ hx
        rw [signed_apply]
        exact h _ fun i => by simpa only [free_apply] using diagonal.mp hx i)
    exact ⟨w,represented hw,by simpa only [cap,pair,sum_add_distrib] using hp⟩
  rintro ⟨w,hw,hp⟩ x hx
  linarith only [hp,(abs_le.mp (charge_bound hw x hx)).2]

theorem centered (he : ∀ i, 0 ≤ e i) :
    (∀ x, (∀ i, |A i x| ≤ e i) → L x ≤ B) ↔
    ∃ w, LinearRule A L w ∧ ∑ i, |w i| * e i ≤ B := by
  simpa [pair] using shifted (A:=A) (L:=L) (B:=B) (b:=0) (e:=e) (by simpa)

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.charge_bound
#print axioms Kasumi.Impact.Port.Adaptive.shifted
#print axioms Kasumi.Impact.Port.Adaptive.centered
