import transmission_bound

/-! Whole-field certificates for a front list, allowing approximate
jump heights and positions. The trial fronts need not be ordered. -/
noncomputable section
namespace Kasumi.Transmission
open Set MeasureTheory

abbrev Row := Front → ℝ

def levels (f : Trace → ℝ) (j : Front) := f j.r - f j.l
def locations (t : ℝ) (j : Front) := point j t

def steps (h z : Row) (x : ℝ) (fs : List Front) :=
  (fs.map (fun j => ray (h j) (z j) x)).sum

def field (c : ℝ) (h z : Row) (fs : List Front) (x : ℝ) := c + steps h z x fs

def bill (a b : ℝ) (k E D : Row) (fs : List Front) :=
  (fs.map (fun j => (b-a)*E j + |k j| * D j)).sum

variable {a b c d t x z : ℝ} {fs : List Front} {l r : Trace}

theorem dormant (ho : ordered t z fs) (hx : x ≤ z) (h : Row) :
    steps h (locations t) x fs = 0 := by
  induction fs generalizing z with
  | nil => rfl
  | cons f fs ih =>
    rw [ordered] at ho
    change ray (h f) (point f t) x + steps h (locations t) x fs = 0
    rw [ray,if_neg (not_lt.mpr (hx.trans ho.1)),ih ho.2 (hx.trans ho.1),zero_add]

theorem field_exact (hc : joined l r fs) (ho : ordered t z fs) (g : Trace → ℝ) (y : ℝ) :
    g (atLabel t y l fs) = field (g l) (levels g) (locations t) fs y := by
  induction fs generalizing l z with
  | nil => exact (add_zero _).symm
  | cons f fs ih =>
    rw [joined] at hc
    rw [ordered] at ho
    obtain ⟨he,hj⟩ := hc
    subst l
    change g (atLabel t y f.l (f::fs)) =
      g f.l + (ray (levels g f) (point f t) y + steps (levels g) (locations t) y fs)
    simp only [atLabel,ray,levels]
    split
    · rw [ih hj ho.2,field]
      ring
    · next hh =>
        rw [dormant ho.2 (not_lt.mp hh)]
        ring

theorem all_steps (hab : a ≤ b) {h p k y E D : Row}
    (he : ∀ j ∈ fs, |h j - k j| ≤ E j) (hd : ∀ j ∈ fs, |p j - y j| ≤ D j) :
    Controls a b (fun x => steps h p x fs - steps k y x fs) (bill a b k E D fs) := by
  induction fs with
  | nil =>
    constructor
    · simp [steps]
    · simp [bill,steps]
  | cons f fs ih =>
    have hf := step_error hab (h f) (p f) (k f) (y f)
    have hf' : Controls a b (fun x => ray (h f) (p f) x - ray (k f) (y f) x)
        ((b-a)*E f + |k f| * D f) :=
      ⟨hf.finite,hf.error.trans (add_le_add (mul_le_mul_of_nonneg_left
        (he f List.mem_cons_self) (sub_nonneg.mpr hab))
        (mul_le_mul_of_nonneg_left (hd f List.mem_cons_self) (abs_nonneg _)))⟩
    have hi := ih (fun j hj => he j (List.mem_cons_of_mem _ hj))
      (fun j hj => hd j (List.mem_cons_of_mem _ hj))
    simpa only [steps,List.map_cons,List.sum_cons,bill,add_sub_add_comm] using add_error hf' hi

theorem whole_field (hab : a ≤ b) (hc : joined l r fs) (ho : ordered t z fs)
    (g : Trace → ℝ) {k y E D : Row} {δ : ℝ}
    (h0 : |g l-c| ≤ δ) (he : ∀ j ∈ fs, |levels g j - k j| ≤ E j)
    (hd : ∀ j ∈ fs, |point j t - y j| ≤ D j) :
    Controls a b (fun x => g (atLabel t x l fs) - field c k y fs x)
      ((b-a)*δ + bill a b k E D fs) := by
  have hi : Controls a b (fun _ => g l-c) ((b-a)*δ) := by
    constructor
    · simp [integrableOn_const]
    · rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
      exact mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hab)
  have hh := add_error hi (all_steps hab (p := locations t) he hd)
  simp only [field_exact hc ho g,field,add_sub_add_comm]
  exact hh

theorem affine_radius {s A B C D m : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : |A-C| ≤ m) (k : |B-D| ≤ m) :
    |((1-s)*A+s*B) - ((1-s)*C+s*D)| ≤ m := by
  rw [show ((1-s)*A+s*B) - ((1-s)*C+s*D) = (1-s)*(A-C) + s*(B-D) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left k hs.1]

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.dormant
#print axioms Kasumi.Transmission.field_exact
#print axioms Kasumi.Transmission.all_steps
#print axioms Kasumi.Transmission.whole_field
#print axioms Kasumi.Transmission.affine_radius
