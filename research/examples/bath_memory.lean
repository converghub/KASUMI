import bath_path_bound

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


def clip (x : ℝ) := max 0 (min 1 x)
def cap (x : ℝ) := max (-1) (min 1 x)
def startE (g : Profile) := ∑ i, ∫ x in (0:ℝ)..1, (g i x)^2/2
def heatIn (A : ℝ → ℝ) (g : Profile) (u : Flow) (t : ℝ) :=
  A t + startE g - storeE u t
def rateK (β : ℝ) (A : ℝ → ℝ) (g : Profile) (u : Flow) (t : ℝ) :=
  (1 + β * clip (heatIn A g u t))/32
def drive (β : ℝ) (A : ℝ → ℝ) (g : Profile) (u : Flow) :=
  source (rateK β A g u) u

variable {A : ℝ → ℝ} {u v : Flow} {β e t : ℝ}

theorem clipped (x : ℝ) : clip x ∈ slab :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem capped (x : ℝ) : |cap x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_error (l x y : ℝ) :
    |max l (min 1 x)-max l (min 1 y)| ≤ |x-y| := by
  rcases le_total x y with h | h
  · have ha := max_le_max (le_refl l) (min_le_min (le_refl (1:ℝ)) h)
    rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  · have ha := max_le_max (le_refl l) (min_le_min (le_refl (1:ℝ)) h)
    rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [max_def,min_def]
    split_ifs <;> linarith

theorem rate_window (hβ : β ∈ slab) (A : ℝ → ℝ) (g : Profile) (u : Flow) (t : ℝ) :
    rateK β A g u t ∈ Icc (1/32:ℝ) (1/16) := by
  have h := clipped (heatIn A g u t)
  unfold rateK
  constructor
  · linarith only [mul_nonneg hβ.1 h.1]
  · linarith only [mul_le_mul hβ.2 h.2 h.1 zero_le_one]

theorem drive_size (hβ : β ∈ slab) (A : ℝ → ℝ) (g : Profile)
    {m : ℝ} (h : Controlled u m) : Controlled (drive β A g u) (m/8) := by
  intro i t ht x hx
  have hk := rate_window hβ A g u t
  have ha := h i t ht x hx
  have hb := h (flipRay i) t ht (1-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have he := (abs_sub _ _).trans (add_le_add hb ha)
  rw [drive,source,abs_mul,abs_of_nonneg (by linarith only [hk.1] : 0 ≤ rateK β A g u t)]
  exact (mul_le_mul hk.2 he (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem energy_error (hc : ∀ i, Box 0 1 1 (u i)) (hd : ∀ i, Box 0 1 1 (v i))
    (hu : Controlled u 1) (hv : Controlled v 1) (he : Near u v e) (ht : t ∈ slab) :
    |storeE u t - storeE v t| ≤ 6*e := by
  have hs (a : Flow) (ha : ∀ i, Box 0 1 1 (a i)) (i : Idx) :
      IntervalIntegrable (fun x => a i t x ^2/2) volume 0 1 :=
    (((slice (ha i) ht).pow 2).div_const 2).intervalIntegrable_of_Icc zero_le_one
  unfold storeE
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hi (i : Idx) : |(∫ x in (0:ℝ)..1, u i t x^2/2) - ∫ x in (0:ℝ)..1, v i t x^2/2| ≤ e := by
    refine (integral_error (e := e) zero_le_one (hs u hc i) (hs v hd i) ?_).trans (by linarith)
    intro x hx
    have h₁ := (abs_add_le _ _).trans (add_le_add (hu i t ht x hx) (hv i t ht x hx))
    have h₂ := he i t ht x hx
    have he' := (abs_nonneg _).trans h₂
    rw [show u i t x^2/2-v i t x^2/2 = (u i t x-v i t x)*(u i t x+v i t x)/2 by ring,
      abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul h₂ h₁ (abs_nonneg _) he']
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans (by norm_num [Idx])

theorem rate_error (hβ : β ∈ slab) (A : ℝ → ℝ) (g : Profile)
    (hc : ∀ i, Box 0 1 1 (u i)) (hd : ∀ i, Box 0 1 1 (v i))
    (hu : Controlled u 1) (hv : Controlled v 1) (he : Near u v e) (ht : t ∈ slab) :
    |rateK β A g u t-rateK β A g v t| ≤ 3*e/16 := by
  have hh : |clip (heatIn A g u t)-clip (heatIn A g v t)| ≤ 6*e := by
    refine (clip_error 0 _ _).trans ?_
    rw [heatIn,heatIn,sub_sub_sub_cancel_left,abs_sub_comm]
    exact energy_error hc hd hu hv he ht
  unfold rateK
  rw [← sub_div,add_sub_add_left_eq_sub,← mul_sub,abs_div,abs_mul,abs_of_nonneg hβ.1,
    abs_of_pos (by norm_num : (0:ℝ)<32)]
  linarith only [(mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans hh]

theorem drive_error (hβ : β ∈ slab) (A : ℝ → ℝ) (g : Profile)
    (hc : ∀ i, Box 0 1 1 (u i)) (hd : ∀ i, Box 0 1 1 (v i))
    (hu : Controlled u 1) (hv : Controlled v 1) (he : Near u v e) :
    Near (drive β A g u) (drive β A g v) (e/2) := by
  intro i t ht x hx
  let j := flipRay i
  have hy : 1-x ∈ slab := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  let z := u j t (1-x) - u i t x
  let w := v j t (1-x) - v i t x
  let c := rateK β A g u t
  let d := rateK β A g v t
  have hw : |w| ≤ 1+1 := (abs_sub _ _).trans (add_le_add (hv j t ht _ hy) (hv i t ht x hx))
  have hz : |z-w| ≤ e+e := by
    unfold z w
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (he j t ht _ hy) (he i t ht x hx))
  have hr : |c-d| ≤ 3*e/16 := rate_error hβ A g hc hd hu hv he ht
  have hr' : 0 ≤ 3*e/16 := (abs_nonneg _).trans hr
  have hk : |c| ≤ 1/16 :=
    abs_le.mpr ⟨le_trans (by norm_num) (rate_window hβ A g u t).1,(rate_window hβ A g u t).2⟩
  change |c*z-d*w| ≤ e/2
  rw [show c*z-d*w = c*(z-w)+(c-d)*w by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hk hz (abs_nonneg _) (by norm_num),
    mul_le_mul hr hw (abs_nonneg _) hr']

end Kasumi.Bath
end
#print axioms Kasumi.Bath.clipped
#print axioms Kasumi.Bath.capped
#print axioms Kasumi.Bath.clip_error
#print axioms Kasumi.Bath.rate_window
#print axioms Kasumi.Bath.drive_size
#print axioms Kasumi.Bath.energy_error
#print axioms Kasumi.Bath.rate_error
#print axioms Kasumi.Bath.drive_error
