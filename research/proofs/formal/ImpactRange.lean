import ImpactShot

/-! Sharp heat ranges in physical units. At zero base pressure neither
endpoint need be realized. A closed error guarantee must still cover both. -/
noncomputable section
namespace Kasumi.Impact
open Set Real

variable (o : Shot)

namespace Shot

def low := o.factor * (o.r^2 - 1 - 2*o.r*log o.r)
def high := o.loss o.G
def center := (o.low + o.high)/2
def radius := (o.high - o.low)/2
def losses := {q | ∃ a, Fits o a ∧ a.heat o.d = q}

theorem low_pos : 0 < o.low := mul_pos o.factor_pos (Shape.lower_pos o.r_gt)
theorem low_lt : o.low < o.high :=
  mul_lt_mul_of_pos_left (Shape.lower o.G_gt o.r_gt) o.factor_pos
theorem radius_pos : 0 < o.radius := half_pos (sub_pos.mpr o.low_lt)

theorem normalized (q : ℝ) :
    q ∈ o.losses ↔ q/o.factor ∈ (fun g => Shape.F g o.r) '' o.allowed := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨_,ha.allowed,?_⟩
    rw [ha.heat,loss,mul_div_cancel_left₀ _ o.factor_pos.ne']
  rintro ⟨g,hg,he⟩
  refine ⟨_,Shot.fits hg,?_⟩
  rw [(Shot.fits hg).heat,loss]
  change o.factor * Shape.F g o.r = q
  dsimp only at he
  rw [he,mul_div_cancel₀ _ o.factor_pos.ne']

theorem sharp_pos (hp : 0 < o.p) : o.losses = Ioc o.low o.high := by
  ext q
  rw [normalized,o.range_pos hp,Shape.image_Ioc o.r_gt o.G_gt,mem_Ioc,mem_Ioc,
    lt_div_iff₀ o.factor_pos,div_le_iff₀ o.factor_pos,low,high,loss]
  simp only [mul_comm o.factor]

theorem sharp_zero (hp : o.p = 0) : o.losses = Ioo o.low o.high := by
  ext q
  rw [normalized,o.range_zero hp,o.cap hp,Shape.image_Ioo o.r_gt,mem_Ioo,mem_Ioo,
    lt_div_iff₀ o.factor_pos,div_lt_iff₀ o.factor_pos,low,high,loss,o.cap hp,Shape.upper o.r_gt]
  simp only [mul_comm o.factor]

theorem span : Ioo o.low o.high ⊆ o.losses ∧ o.losses ⊆ Icc o.low o.high := by
  rcases o.pressure.eq_or_lt with h|h
  · rw [o.sharp_zero h.symm]
    exact ⟨Subset.rfl,Ioo_subset_Icc_self⟩
  rw [o.sharp_pos h]
  exact ⟨Ioo_subset_Ioc_self,Ioc_subset_Icc_self⟩

theorem identifies {q : ℝ} (hq : q ∈ o.losses) :
    ∃! a, Fits o a ∧ a.heat o.d = q := by
  obtain ⟨a,h,rfl⟩ := hq
  exact ⟨a,⟨h,rfl⟩,fun _ t => (t.1.heat_iff h).mp t.2⟩

end Shot

theorem interval_error {A : Set ℝ} {l h : ℝ} (hl : l < h)
    (hin : Ioo l h ⊆ A) (hout : A ⊆ Icc l h) (x e : ℝ) :
    (∀ z ∈ A, |x - z| ≤ e) ↔ x - l ≤ e ∧ h - x ≤ e := by
  constructor
  · intro he
    constructor
    · by_contra! hn
      obtain ⟨z,hz,hz'⟩ := exists_between
        (lt_min hl (show l < x-e by linarith only [hn]))
      obtain ⟨u,v⟩ := lt_min_iff.mp hz'
      linarith only [v,(abs_le.mp (he z (hin ⟨hz,u⟩))).2]
    by_contra! hn
    obtain ⟨z,hz,hz'⟩ := exists_between
      (max_lt hl (show x+e < h by linarith only [hn]))
    obtain ⟨u,v⟩ := max_lt_iff.mp hz
    linarith only [v,(abs_le.mp (he z (hin ⟨u,hz'⟩))).1]
  rintro ⟨a,b⟩ z hz
  obtain ⟨c,d⟩ := hout hz
  rw [abs_le]
  constructor <;> linarith

namespace Shot

theorem error_iff (x e : ℝ) :
    (∀ a, Fits o a → |x - a.heat o.d| ≤ e) ↔ o.radius + |x-o.center| ≤ e := by
  have he : (∀ a, Fits o a → |x - a.heat o.d| ≤ e) ↔
      ∀ z ∈ o.losses, |x-z| ≤ e := by
    refine ⟨?_,fun h a ha => h _ ⟨a,ha,rfl⟩⟩
    rintro h _ ⟨a,ha,rfl⟩
    exact h a ha
  rw [he,interval_error o.low_lt o.span.1 o.span.2,←le_sub_iff_add_le',abs_le,radius,center]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem minimax :
    (∀ a, Fits o a → |o.center - a.heat o.d| ≤ o.radius) ∧
    (∀ x e, (∀ a, Fits o a → |x-a.heat o.d| ≤ e) → o.radius ≤ e) ∧
    (∀ x, (∀ a, Fits o a → |x-a.heat o.d| ≤ o.radius) → x = o.center) := by
  refine ⟨(o.error_iff _ _).mpr (by simp),fun x e h =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((o.error_iff x e).mp h),fun x h => ?_⟩
  have p := (o.error_iff x o.radius).mp h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [p]) (abs_nonneg _)))

end Shot

end Kasumi.Impact
#print axioms Kasumi.Impact.Shot.low_pos
#print axioms Kasumi.Impact.Shot.low_lt
#print axioms Kasumi.Impact.Shot.radius_pos
#print axioms Kasumi.Impact.Shot.normalized
#print axioms Kasumi.Impact.Shot.sharp_pos
#print axioms Kasumi.Impact.Shot.sharp_zero
#print axioms Kasumi.Impact.Shot.span
#print axioms Kasumi.Impact.Shot.identifies
#print axioms Kasumi.Impact.interval_error
#print axioms Kasumi.Impact.Shot.error_iff
#print axioms Kasumi.Impact.Shot.minimax
