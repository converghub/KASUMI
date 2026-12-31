import onset_noise
import onset_slab

/-! WP 48. Recovering thermal histories in a coupled flow from a noisy final entropy field. -/
noncomputable section

namespace Kasumi.Onset
open General Coupled MeasureTheory Filter Set

/-- Lower essential limit in spatial neighbourhoods. It is insensitive
to changes on null sets. No measurability of a representative of the
input is required. -/
def lowerSet (d : Vec → ℝ) (u : Vec) :=
  {r : ℝ | ∃ s, IsOpen s ∧ u ∈ s ∧ ∀ᵐ x ∂volume, x ∈ s → r ≤ d x}

def clean (d : Vec → ℝ) (u : Vec) := sSup (lowerSet d u)

theorem clean_congr {d e : Vec → ℝ} (h : d =ᵐ[volume] e) : clean d = clean e := by
  have m {f g : Vec → ℝ} (t : f =ᵐ[volume] g) (u : Vec) : lowerSet f u ⊆ lowerSet g u := by
    rintro r ⟨s,hs,hx,hr⟩
    refine ⟨s,hs,hx,?_⟩
    filter_upwards [t,hr] with v hv hy hi using (hy hi).trans_eq hv
  funext u
  exact congrArg sSup (Subset.antisymm (m h u) (m h.symm u))

theorem clean_bound {d f : Vec → ℝ} {η : ℝ}
    (hf : Continuous f) (h : ∀ᵐ u ∂volume, |f u-d u| ≤ η) (u : Vec) :
    |f u-clean d u| ≤ η := by
  have lo (r : ℝ) (a : r < f u-η) : r ∈ lowerSet d u := by
    refine ⟨{x | r+η < f x},isOpen_lt continuous_const hf,show r+η < f u by linarith,?_⟩
    filter_upwards [h] with x hx hi
    change r+η < f x at hi
    linarith only [hi,(abs_le.mp hx).2]
  have ne : (lowerSet d u).Nonempty := ⟨_,lo (f u-η-1) (by linarith)⟩
  have hi (r : ℝ) (a : r ∈ lowerSet d u) : r ≤ f u+η := by
    obtain ⟨s,hs,hx,k⟩ := a
    by_contra! hc
    let w := s ∩ {x | f x < r-η}
    have ho : IsOpen w := hs.inter (isOpen_lt hf continuous_const)
    have hw : u ∈ w := ⟨hx,by change f u < r-η;linarith⟩
    have h₀ : ∀ᵐ x ∂volume, x ∉ w := by
      filter_upwards [h,k] with y hy hn hv
      have j := hn hv.1
      have p : f y < r-η := hv.2
      linarith only [p,j,(abs_le.mp hy).1]
    exact (ho.measure_pos volume ⟨_,hw⟩).ne' (measure_zero_iff_ae_nmem.mpr h₀)
  have hub : clean d u ≤ f u+η := csSup_le ne hi
  have hlb : f u-η ≤ clean d u := by
    by_contra! h₁
    obtain ⟨r,h₂,h₃⟩ := exists_between h₁
    exact (not_le.mpr h₂) (le_csSup (show BddAbove (lowerSet d u) from ⟨_,hi⟩) (lo r h₃))
  rw [abs_le]
  constructor <;> linarith only [hub,hlb]

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial

def baseline (g : Active.Mixed) (b : ℝ) (c : Bool) (x : X) :=
  let B := base b x
  (∑ i, if i = liquid ∨ i = solid then 0 else Entropy.component g i c 0 x) +
    (Real.log B+Real.log (B+1))

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T η : ℝ} {z : Active.Mixed}

theorem baseline_eq (b a : ℝ) (c : Bool) (x : X) :
    baseline (background q M Y Z b a) b c x = Entropy.total (flow q M Y Z b a 0 0) c 0 x := by
  let g := background q M Y Z b a
  let P := flow q M Y Z b a 0 0
  let B := base b x
  have ht := pair q M Y Z b a
  have e (i : Species) :
      Entropy.component P i c 0 x =
        (if i = liquid ∨ i = solid then 0 else Entropy.component g i c 0 x) +
          ((if liquid = i then Real.log B else 0) + (if solid = i then Real.log (B+1) else 0)) := by
    by_cases hi : i = liquid
    · subst i
      have h₁ : (P.field c liquid).ρ x = 1 := ht.rho c liquid (.inl rfl) x
      have h₂ : P.entropy c liquid x = Real.log B := by
        unfold P flow trial
        rw [(Carrier.cold ht _ _ c x).2.2,Pi.zero_apply,add_zero]
        rfl
      simp only [Entropy.component,Entropy.specific,Bulk.Field.mass,Fin.cases_zero,h₁,h₂]
      simp +decide [solid,liquid,gas]
    by_cases hj : i = solid
    · subst i
      have h₁ : (P.field c solid).ρ x = 1 := ht.rho c solid (.inr rfl) x
      have h₂ : P.entropy c solid x = Real.log (B+1) := by
        unfold P flow trial
        rw [(Carrier.hot ht _ _ c x).2.2,Pi.zero_apply,sub_zero]
        rfl
      simp only [Entropy.component,Entropy.specific,Bulk.Field.mass,Fin.cases_zero,h₁,h₂]
      simp +decide [solid,liquid,gas]
    have r := Carrier.unchanged g (0 : Scalar) (source b M q.Q 0 0) c hi hj
    unfold Entropy.component Entropy.specific P flow trial g
    simp only [g] at r
    simp only [hi,hj,Ne.symm hi,Ne.symm hj,false_or,if_false,add_zero,r.1,r.2.1]
  change baseline g b c x = ∑ i, Entropy.component P i c 0 x
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

def Matches (b a T η : ℝ) (z : Active.Mixed) (d : Vec → ℝ) :=
  ∀ᵐ u : Vec ∂volume, ∀ c, place T u ∈ z.geo.cell c →
    |Entropy.total z c 0 (place T u) - baseline (background q M Y Z b a) b c (place T u) - d u| ≤ η

def level (b T : ℝ) := 1+b^2*T

def width (b T η : ℝ) := Entropy.radius (level b T) (top T) η

theorem level_one (b : ℝ) (ht : 0 ≤ T) : 1 ≤ level b T :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)

theorem top_mem (T : ℝ) : top T ∈ Icc (0:ℝ) (1/2) := Ico_subset_Icc_self (top_range T)

theorem identity (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (f : Full (background q M Y Z b a).geo) (d : Vec → ℝ) (η : ℝ) :
    Matches q M Y Z b a T η z d ↔ ∀ᵐ u : Vec ∂volume,
      |Entropy.rise (level b T) (part f b z liquid (place T u))-d u| ≤ η := by
  have r (u : Vec) (c : Bool) (hc : place T u ∈ z.geo.cell c) :
      Entropy.total z c 0 (place T u) - baseline (background q M Y Z b a) b c (place T u) =
        Entropy.rise (level b T) (part f b z liquid (place T u)) := by
    rw [baseline_eq]
    rw [hz.rows.geometry] at hc
    have hi : place T u ∈ region (background q M Y Z b a).geo c := by
      rw [actual_region]
      exact subset_closure hc
    exact (calibrated q M Y Z hb ha hz f hi ht).1
  constructor
  · intro h
    filter_upwards [h,side q M Y Z b a T] with u j v
    rw [← hz.rows.geometry] at v
    obtain ⟨c,hc⟩ := v
    rw [← r u c hc]
    exact j c hc
  intro h
  filter_upwards [h] with u j c hc
  rw [r u c hc]
  exact j

theorem sound (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (f : Full (background q M Y Z b a).geo)
    {d : Vec → ℝ} (h : Matches q M Y Z b a T η z d) (u : Vec) :
    |Entropy.rise (level b T) (part f b z liquid (place T u))-clean d u| ≤ η := by
  let w := part f b z liquid
  have s := solution q M Y Z hb ha
  have t := trajectory (consistent (partition q M Y Z b a) s) (pair q M Y Z b a) s hz.rows f
  have r : Continuous (fun v => w (place T v)) := t.continuous.comp (continuous_place T)
  have hL := one_pos.trans_le (level_one b ht)
  have p (x : Vec) := Entropy.product_pos hL
    (Icc_subset_Icc_right (top_mem T).2 (terminal_range t ht (x := place T x) rfl))
  have j := Entropy.product_pos hL (u := 0) ⟨le_rfl,by norm_num⟩
  apply clean_bound _ ((identity q M Y Z hb ha ht hz f d η).mp h)
  exact (((continuous_const.add r).mul (continuous_const.add (continuous_const.sub r))).div_const
    _).log (fun v => (div_pos (p v) j).ne')

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial

def spatial (x : X) : Vec := ![x 1,x 2,x 3]

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T η : ℝ} {z : Active.Mixed} {d : Vec → ℝ}

/-- The estimator reads the data at the end of the material trajectory.
It uses the smaller of the local and global caps automatically. -/
def infer (b T η : ℝ) (d : Vec → ℝ) (x : X) :=
  let r := line b M x T
  let y := clean d (spatial r)
  let m := Entropy.estimate (level b T) (Entropy.limit b M q.Q r) η y
  back (Trigger.amp b M q.Q r-Trigger.amp b M q.Q x) m

theorem infer_congr (b T η : ℝ) {d e : Vec → ℝ} (h : d =ᵐ[volume] e) :
    infer q M b T η d = infer q M b T η e := by
  funext x
  unfold infer
  rw [clean_congr h]

theorem cap_range {x : X} (ht : 0 ≤ T) (h : x 0 = T) :
    Entropy.limit b M q.Q x ∈ Icc 0 (top T) := by
  have e := track (Ignition.active b M q.Q (δ := 0) le_rfl (by norm_num))
  simpa only [Entropy.limit,Trigger.path,mul_zero,zero_mul,add_zero] using terminal_range e ht h

theorem back_range {A B m : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) (hm : m ∈ Icc 0 (B^2)) :
    back (B-A) m ∈ Icc 0 (A^2) := by
  have e := (Real.sqrt_le_sqrt hm.2).trans_eq (Real.sqrt_sq (ha.trans hab))
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) ha) 2⟩

theorem infer_bounds (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (hz : Closed q M Y Z b a 0 z) (f : Full (background q M Y Z b a).geo)
    (h : Matches q M Y Z b a T η z d) {x : X} (hx : x 0 ∈ Icc (0:ℝ) T) :
    let m := infer q M b T η d x
    m ∈ Icc 0 (Entropy.limit b M q.Q x) ∧
      |m-part f b z liquid x| ≤ width b T η := by
  let u := part f b z liquid
  let r := line b M x T
  have h₀ : r 0 = T := clock _ _ _ _
  have h₁ := one_pos.trans_le (level_one b ht)
  have s := solution q M Y Z hb ha
  have t := trajectory (consistent (partition q M Y Z b a) s) (pair q M Y Z b a) s hz.rows f
  have j := sound q M Y Z hb ha ht hz f h (spatial r)
  rw [show place T (spatial r) = r from place_eq h₀] at j
  have g : u r ∈ Icc 0 (Entropy.limit b M q.Q r) := by
    simpa only [Entropy.limit,Trigger.path,mul_zero,zero_mul,add_zero,mem_Icc] using
      track_bound t le_rfl (ht.trans_eq h₀.symm)
  have p := Entropy.estimate_global h₁ le_rfl (top_mem T) (cap_range q M ht h₀) he g j
  have p₁ := Entropy.estimate_range h₁ (Entropy.limit_bound b M q.Q r) η (clean d (spatial r))
  have l := clock_mono (t.along x) hx.1 ht hx.2
  rw [here] at l
  refine ⟨back_range (Trigger.amp_bounds _ _ _ _).1 l p₁,?_⟩
  rw [back_exact t hx]
  exact (back_gain (sub_nonneg.mpr l) p₁.1 g.1).trans p

def Certifies (b a T η R : ℝ) (F : (Vec → ℝ) → X → ℝ) :=
  ∀ z, Closed q M Y Z b a 0 z → ∀ d, Matches q M Y Z b a T η z d →
  ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T →
    |base b x + F d x - (z.field c liquid).e x| ≤ R

theorem certifies (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    {R : ℝ} (hr : width b T η ≤ R) :
    Certifies q M Y Z b a T η R (infer q M b T η) := by
  intro z hz d h c x hx hi
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  have f := fill k s.cover
  rw [hz.rows.geometry,← actual_region] at hx
  rw [(two_values (consistent k s) (pair q M Y Z b a) s hz.rows f hx).1,add_sub_add_left_eq_sub]
  exact (infer_bounds q M Y Z hb ha ht he hz f h hi).2.trans hr

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial

def amplitude (T : ℝ) (u : Vec) :=
  ((1/4) * ∏ i, Trigger.gate (u i)) * T^2 / (1+T^2)

def delay (T k : ℝ) (u : Vec) := (1-Real.sqrt k)*amplitude T u

theorem amplitude_c1 (T : ℝ) : ContDiff ℝ 1 (amplitude T) :=
  by
    have h (i : Axis) := Trigger.gate_c1.comp (contDiff_apply ℝ ℝ i)
    unfold amplitude
    simp only [Fin.prod_univ_three]
    exact ((contDiff_const.mul (((h 0).mul (h 1)).mul (h 2))).mul contDiff_const).div_const _

theorem amplitude_nonneg (T : ℝ) (u : Vec) : 0 ≤ amplitude T u :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ =>
    (Trigger.gate_bounds _).1)) (sq_nonneg _)) (by positivity)

variable {k T : ℝ}

theorem selected (b U Q T : ℝ) (hk : k ∈ Icc (0:ℝ) 1) :
    History b U Q 0 (wait b U Q (delay T k)) :=
  waiting b U Q (contDiff_const.mul (amplitude_c1 T)) fun u =>
    mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hk.2⟩))
      (amplitude_nonneg T u)

theorem scaled_value (b U Q : ℝ) (hk : k ∈ Icc (0:ℝ) 1) {x : X} (h : x 0 = T) :
    wait b U Q (delay T k) x = k * Entropy.limit b U Q x := by
  have a : amplitude T (Trigger.label b U Q x) = Trigger.amp b U Q x := by
    rw [← h];rfl
  have v := (Trigger.amp_bounds b U Q x).1
  unfold wait delay Evolve.start Entropy.limit
  rw [a,show Trigger.amp b U Q x - (1-Real.sqrt k)*Trigger.amp b U Q x =
    Real.sqrt k*Trigger.amp b U Q x by ring, max_eq_left (by positivity),mul_pow,Real.sq_sqrt hk.1]

theorem cap_le (T : ℝ) : top T ≤ 1/16 := by
  have h : (1/4)*T^2/(1+T^2) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

theorem at_center (b U Q T : ℝ) :
    Entropy.limit b U Q (Entropy.central U Q T) = top T := by
  have e : Trigger.label b U Q (Entropy.central U Q T) = 0 := by
    funext i
    fin_cases i <;> simp [Entropy.central,Trigger.label]
  unfold Entropy.limit Trigger.amp Trigger.beta
  rw [e]
  simp [Trigger.gate,top,Entropy.central]

theorem scale_choice (B T : ℝ) (hp : 0 < B) {η : ℝ} (he : 0 ≤ η) :
    ∃ k ∈ Icc (0:ℝ) 1, k * top T = Entropy.left B (top T) η := by
  obtain ⟨⟨hl,hu⟩,_⟩ := Entropy.left_spec hp (top_mem T) he
  rcases (top_mem T).1.eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  exact ⟨_,⟨div_nonneg hl h.le,div_le_one_of_le₀ hu h.le⟩,div_mul_cancel₀ _ h.ne'⟩

theorem small_gap {r B η : ℝ} (h : 1 ≤ B) (hk : k ∈ Icc (0:ℝ) 1)
    (hk' : k * top T = Entropy.left B (top T) η)
    (hr : r ∈ Icc 0 (top T)) (he : 0 ≤ η) :
    |Entropy.rise B (k*r) - (Entropy.rise B r-η)| ≤ η := by
  have H := one_pos.trans_le h
  have a := (Icc_subset_Icc_right (cap_le T)) hr
  have g := Entropy.scaled h hk a ⟨(top_mem T).1,cap_le T⟩ hr.2
  dsimp only at g
  rw [hk'] at g
  have v := g.trans (Entropy.left_gap H (top_mem T) he)
  have hl : k*r ≤ r := mul_le_of_le_one_left hr.1 hk.2
  have j := hr.2.trans (top_mem T).2
  have i := (Entropy.rise_strict H).monotoneOn
    ⟨mul_nonneg hk.1 hr.1,hl.trans j⟩ ⟨hr.1,j⟩ hl
  rw [abs_le]
  constructor <;> linarith only [v,i]

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T η R : ℝ} {d : Vec → ℝ}

theorem explicit_matches (hb : 0 ≤ b) (ha : 0 ≤ a) {w : Scalar} (hw : History b M q.Q 0 w)
    (ht : 0 ≤ T) (h : ∀ u, |Entropy.rise (level b T) (w (place T u))-d u| ≤ η) :
    Matches q M Y Z b a T η (flow q M Y Z b a 0 w) d := by
  have j := closed q M Y Z hb ha le_rfl (by norm_num) hw
  have f := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover
  apply (identity q M Y Z hb ha ht j f d η).mpr
  unfold flow
  rw [recovers (pair q M Y Z b a)]
  exact Eventually.of_forall h

theorem common_record (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η) :
    ∃ d : Vec → ℝ, ∃ u v : Scalar,
      History b M q.Q 0 u ∧ History b M q.Q 0 v ∧
      Matches q M Y Z b a T η (flow q M Y Z b a 0 u) d ∧
      Matches q M Y Z b a T η (flow q M Y Z b a 0 v) d ∧
      u (Entropy.central M q.Q T) - v (Entropy.central M q.Q T) = 2*width b T η := by
  have h := level_one b ht
  obtain ⟨k,hk,hv⟩ := scale_choice _ T (one_pos.trans_le h) he
  let d := fun u : Vec => Entropy.rise (level b T) (Entropy.limit b M q.Q (place T u)) - η
  have l := Ignition.active b M q.Q (δ := 0) le_rfl (by norm_num)
  have r := selected b M q.Q T hk
  refine ⟨d,_,_,l,r,explicit_matches q M Y Z hb ha l ht ?_,explicit_matches q M Y Z hb ha r ht ?_,?_⟩
  · intro u
    rw [show Trigger.path b M q.Q 0 (place T u) = Entropy.limit b M q.Q (place T u)
      by simp [Trigger.path,Entropy.limit]]
    unfold d
    rw [sub_sub_cancel,abs_of_nonneg he]
  · intro u
    rw [scaled_value b M q.Q hk (T := T) rfl]
    exact small_gap h hk hv (cap_range q M ht rfl) he
  rw [scaled_value b M q.Q hk (T := T) rfl, at_center, hv,
    show Trigger.path b M q.Q 0 (Entropy.central M q.Q T) = top T by
      simpa only [Trigger.path,Entropy.limit,zero_mul,mul_zero,add_zero] using at_center b M q.Q T]
  unfold width Entropy.radius
  ring

theorem necessary_width (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    {F : (Vec → ℝ) → X → ℝ} (h : Certifies q M Y Z b a T η R F) : width b T η ≤ R := by
  obtain ⟨d,u,v,hu,hv,h₁,h₂,gap⟩ := common_record q M Y Z hb ha ht he
  let x := Entropy.central M q.Q T
  obtain ⟨c,hc⟩ := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover x
  rw [actual_region] at hc
  have ht' : x 0 ∈ Icc (0:ℝ) T := right_mem_Icc.mpr ht
  have e := h _ (closed q M Y Z hb ha le_rfl (by norm_num) hu) d h₁ c x hc ht'
  have f := h _ (closed q M Y Z hb ha le_rfl (by norm_num) hv) d h₂ c x hc ht'
  unfold flow trial at e f
  have p := pair q M Y Z b a
  rw [(Carrier.cold p _ _ c x).1] at e f
  change u x - v x = _ at gap
  linarith only [gap,(abs_le.mp e).1,(abs_le.mp f).2]

/-- This quantifies over maps of the entire three-dimensional record,
including nonlinear and nonlocal reconstructions. -/
theorem nonlocal (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η) (R : ℝ) :
    (∃ F, Certifies q M Y Z b a T η R F) ↔ width b T η ≤ R :=
  ⟨fun ⟨_,h⟩ => necessary_width q M Y Z hb ha ht he h,
    fun r => ⟨_,certifies q M Y Z hb ha ht he r⟩⟩

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
open scoped Topology

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T η : ℝ} {z : Active.Mixed} {d : Vec → ℝ}

theorem swap_history (b a : ℝ) {w v : Scalar} {x : X} (h : w x = v x)
    (c : Bool) {p : Active.Mixed} {r : ℝ}
    (e : LocalError p (flow q M Y Z b a 0 w) c x r) :
    LocalError p (flow q M Y Z b a 0 v) c x r := by
  have ht : Ignition.source b M q.Q 0 w x = Ignition.source b M q.Q 0 v x := by unfold Ignition.source;rw [h]
  intro i
  obtain ⟨m,u,j,l⟩ := e i
  have g := Carrier.coincide (background q M Y Z b a) liquid solid h ht c i
  have h₁ : ((flow q M Y Z b a 0 w).field c i).e x = ((flow q M Y Z b a 0 v).field c i).e x :=
    congrArg Face.Trace.thermal g.1
  have h₂ : (flow q M Y Z b a 0 w).entropy c i x = (flow q M Y Z b a 0 v).entropy c i x :=
    congrArg Face.Trace.entropy g.1
  have h₃ : (flow q M Y Z b a 0 w).input c x = (flow q M Y Z b a 0 v).input c x := g.2.2.2.2.1
  rw [← h₁,← h₂,← h₃]
  exact ⟨m,u,j,l⟩

/-- The output is a collection of estimates. Its values at individual
sites have exact witnesses, which may differ from one site to another. -/
theorem reconstruct (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (hz : Closed q M Y Z b a 0 z) (h : Matches q M Y Z b a T η z d) :
    let w := infer q M b T η d
    ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T →
      LocalError z (flow q M Y Z b a 0 w) c x (width b T η) := by
  intro w c x hx hi
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  have f := fill k s.cover
  have h₁ := infer_bounds q M Y Z hb ha ht he hz f h hi
  obtain ⟨v,hv,hx₁⟩ := (Ignition.attainable b M q.Q x hi.1).mpr h₁.1
  have hv₁ := closed q M Y Z hb ha le_rfl (by norm_num) hv
  rw [hz.rows.geometry,← actual_region] at hx
  apply swap_history q M Y Z b a hx₁
  apply local_bound q M Y Z hb ha hz hv₁ f hx hi.1
  unfold flow
  rw [recovers (pair q M Y Z b a),hx₁,abs_sub_comm]
  exact h₁.2

theorem asymptotic (b : ℝ) (ht : 0 < T) :
    Tendsto (fun η => width b T η / η) (𝓝[>] 0) (𝓝 ((sensitivity b T)⁻¹)) :=
  Entropy.radius_limit (one_pos.trans_le (level_one b ht.le)) (R := top T)
    ⟨by unfold top; positivity,(top_range T).2⟩

theorem saturation (b : ℝ) (ht : 0 ≤ T) (he : 0 ≤ η) :
    width b T η = top T/2 ↔ Entropy.rise (level b T) (top T) ≤ 2*η :=
  Entropy.saturation (one_pos.trans_le (level_one b ht)) (top_mem T) he

theorem exact_record (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (h : Matches q M Y Z b a T 0 z d) :
    let w := infer q M b T 0 d
    ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T →
      SameSite z (flow q M Y Z b a 0 w) c x := by
  intro w c x hx hi
  have h₁ := reconstruct q M Y Z hb ha ht le_rfl hz h c x hx hi
  rw [width,Entropy.noiseless (one_pos.trans_le (level_one b ht)) (top_mem T)] at h₁
  constructor
  · funext i
    have e := (h₁ i).2.2.2
    rw [changeBound,Real.sqrt_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at e
    exact e
  intro i
  obtain ⟨u,v,j,_⟩ := h₁ i
  rw [abs_nonpos_iff,sub_eq_zero] at v j
  dsimp only [w]
  rw [j,u]
  simp only [traceAt,v,and_self]
  exact ⟨rfl,trivial⟩

end Kasumi.Onset

end

#print axioms Kasumi.Onset.clean_congr
#print axioms Kasumi.Onset.clean_bound
#print axioms Kasumi.Onset.baseline_eq
#print axioms Kasumi.Onset.level_one
#print axioms Kasumi.Onset.top_mem
#print axioms Kasumi.Onset.identity
#print axioms Kasumi.Onset.sound
#print axioms Kasumi.Onset.infer_congr
#print axioms Kasumi.Onset.cap_range
#print axioms Kasumi.Onset.back_range
#print axioms Kasumi.Onset.infer_bounds
#print axioms Kasumi.Onset.certifies
#print axioms Kasumi.Onset.amplitude_c1
#print axioms Kasumi.Onset.amplitude_nonneg
#print axioms Kasumi.Onset.selected
#print axioms Kasumi.Onset.scaled_value
#print axioms Kasumi.Onset.cap_le
#print axioms Kasumi.Onset.at_center
#print axioms Kasumi.Onset.scale_choice
#print axioms Kasumi.Onset.small_gap
#print axioms Kasumi.Onset.explicit_matches
#print axioms Kasumi.Onset.common_record
#print axioms Kasumi.Onset.necessary_width
#print axioms Kasumi.Onset.nonlocal
#print axioms Kasumi.Onset.swap_history
#print axioms Kasumi.Onset.reconstruct
#print axioms Kasumi.Onset.asymptotic
#print axioms Kasumi.Onset.saturation
#print axioms Kasumi.Onset.exact_record
