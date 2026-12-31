import onset
import power_gap
import selection_report

/-! WP 52. Sharp joint reconstruction of the two thermal states and all constituent supplies from one terminal entropy field. The upper bound includes continuous distributional histories. All lower witnesses have differentiable extensions. -/
noncomputable section

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

def transfer (k d r w : ℝ) := 2*r*k*max (Real.sqrt w-k*d) 0

def midpoint (B R η d k r y : ℝ) :=
  let lo := Entropy.raw B (Entropy.floorReading (y-η))
  let hi := Entropy.raw B (Entropy.ceilReading B ((k*R)^2) (y+η))
  (transfer k d r lo + transfer k d r hi)/2

theorem transfer_mono {r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) :
    Monotone (transfer k d r) := by
  intro u v h
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_right (Real.sqrt_le_sqrt h) (k*d)) le_rfl) (by positivity)

theorem transfer_error (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) (hk : k ∈ Icc (0:ℝ) 1) {r : ℝ} (hv : 0 ≤ r)
    (hu : u ∈ Icc 0 ((k*R)^2)) (hy : |Entropy.rise B u-y| ≤ η) :
    |midpoint B R η d k r y-transfer k d r u| ≤ r * gap B R η d := by
  have hm : (k*R)^2 ∈ Icc (0:ℝ) (1/2) :=
    square ⟨mul_nonneg hk.1 hr.1,(mul_le_of_le_one_left hr.1 hk.2).trans hr.2⟩
  obtain ⟨e,f,i,j,_⟩ := Entropy.estimate_bounds (one_pos.trans_le h) hm hu hy
  have z := (Entropy.rise_strict (one_pos.trans_le h)).monotoneOn
    (Icc_subset_Icc_right hm.2 e) (Icc_subset_Icc_right hm.2 f) (i.1.trans i.2)
  have p := sharp h hr he hd hk e f (by rw [abs_of_nonneg (sub_nonneg.mpr z)]; exact j)
  have g := transfer_mono (d:=d) hk.1 hv i.1
  have l := transfer_mono (d:=d) hk.1 hv i.2
  have q := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (le_abs_self _) hk.1).trans p) hv
  unfold midpoint
  unfold transfer at g l ⊢
  rw [abs_le]
  constructor <;> linarith only [q,g,l]

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

def labelWeight (b U Q : ℝ) (x : X) := 4*Trigger.beta b U Q x

theorem label_range (b U Q : ℝ) (x : X) :
    labelWeight b U Q x ∈ Icc (0:ℝ) 1 := by
  have h := Trigger.beta_bounds b U Q x
  unfold labelWeight
  constructor <;> linarith only [h.1,h.2]

theorem center_weight (b U Q t : ℝ) :
    labelWeight b U Q (Entropy.central U Q t) = 1 := by
  have h : Trigger.label b U Q (Entropy.central U Q t) = 0 := by
    ext i
    fin_cases i <;> simp [Trigger.label,Entropy.central]
  simp [labelWeight,Trigger.beta,h,Trigger.gate]

theorem along_amp (b U Q : ℝ) (x : X) (t : ℝ) :
    Trigger.amp b U Q (line b U x t) = labelWeight b U Q x * clock t := by
  rw [Trigger.amp,Ignition.clock,labelWeight,clock]
  rw [line,Trigger.beta_along]
  ring

theorem local_amp (b U Q : ℝ) (x : X) :
    Trigger.amp b U Q x = labelWeight b U Q x * clock (x 0) := by
  simpa only [here] using along_amp b U Q x (x 0)

theorem local_speed (b U Q : ℝ) (x : X) :
    Trigger.speed b U Q x = labelWeight b U Q x * rate (x 0) := by
  unfold Trigger.speed labelWeight rate
  field_simp
  ring

theorem local_terminal (b U Q : ℝ) (x : X) (T : ℝ) :
    Entropy.limit b U Q (line b U x T) = (labelWeight b U Q x*clock T)^2 := by
  rw [Entropy.limit,along_amp]

theorem track_range {w : Scalar} (h : Track b U Q 0 w) (ht : 0 ≤ x 0) :
    w x ∈ Icc 0 (Entropy.limit b U Q x) := by
  simpa only [Trigger.path,mul_zero,zero_mul,add_zero,Entropy.limit,mem_Icc] using
    track_bound h le_rfl ht

theorem rate_nonnegative (ht : 0 ≤ t) : 0 ≤ rate t := by unfold rate; positivity

theorem source_exact {w : Scalar} (h : Track b U Q 0 w) (hx : x 0 ∈ Icc (0:ℝ) T) :
    source b U Q 0 w x = transfer (labelWeight b U Q x) (clock T-clock (x 0))
      (rate (x 0)) (w (line b U x T)) := by
  have p := track_range h hx.1
  have a := Trigger.amp_bounds b U Q x
  have q : w x ∈ Icc (0:ℝ) (1/16) :=
    ⟨p.1,p.2.trans ((pow_le_pow_left₀ a.1 a.2 2).trans (by norm_num))⟩
  rw [Selection.forward_factor _ _ _ q,local_speed,back_exact h hx,along_amp,local_amp]
  unfold back Evolve.start transfer
  rw [Real.sqrt_sq (le_max_right _ _),mul_sub]
  ring

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

def Model (b a : ℝ) (z : Active.Mixed) :=
  Closed q M Y Z b a 0 z ∨
    ∃ w v, Selection.Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v ∧
      z = Selection.mixture q M Y Z b a (Trigger.law b M q.Q 0) w v

structure Represents (b a : ℝ) (z : Active.Mixed) (w : Scalar) : Prop where
  geometry : z.geo = (background q M Y Z b a).geo
  curve : Track b M q.Q 0 w
  fields : ∀ c, ∀ x ∈ closure (z.geo.cell c),
    Selection.EqualField z (flow q M Y Z b a 0 w) c x

theorem weak_track (h : Selection.WeakIVP b M (Trigger.law b M q.Q 0) w) :
    Track b M q.Q 0 w := by
  obtain ⟨r,s,e⟩ := (Selection.weak_iff (Trigger.law_continuous _ _ _ _)).mp h
  exact ⟨r,(Selection.singular_tracks e r s).2⟩

theorem represents (hb : 0 ≤ b) (ha : 0 ≤ a) (hz : Model q M Y Z b a z) :
    ∃ w, Represents q M Y Z b a z w := by
  rcases hz with h|⟨w,v,h,rfl⟩
  · let f := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover
    exact ⟨_,h.rows.geometry,weak_track q M (Selection.piecewise_weak hb ha h f),
      Selection.projection hb ha h f⟩
  obtain ⟨r,rfl⟩ := Selection.full_reduction hb ha (Trigger.law_continuous _ _ _ _) h
  exact ⟨w,rfl,weak_track q M r,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem projected_total {c : Bool} (h : Selection.EqualField z p c x) :
    Entropy.total z c 0 x = Entropy.total p c 0 x := by
  apply Finset.sum_congr rfl
  intro i _
  have a : (z.field c i).ρ x = (p.field c i).ρ x := by
    rw [(h i).1]
  simp only [Entropy.component,Entropy.specific,Bulk.Field.mass,Fin.cases_zero,zero_div,a,(h i).2.2.1]

theorem observation (hz : Represents q M Y Z b a z w) (ht : 0 ≤ T) (D : Vec → ℝ) (η : ℝ) :
    Matches q M Y Z b a T η z D ↔ ∀ᵐ u : Vec ∂volume,
      |Entropy.rise (level b T) (w (place T u))-D u| ≤ η := by
  have r (u : Vec) (c : Bool) (hc : place T u ∈ z.geo.cell c) :
      Entropy.total z c 0 (place T u) - baseline (background q M Y Z b a) b c (place T u) =
        Entropy.rise (level b T) (w (place T u)) := by
    rw [projected_total (hz.fields c _ (subset_closure hc)),baseline_eq]
    exact Entropy.read_eq q M Y Z b a 0 w c ht
      (Icc_subset_Icc_right (top_mem T).2 (terminal_range hz.curve ht rfl))
  constructor
  · intro h
    filter_upwards [h,side q M Y Z b a T] with u j v
    rw [← hz.geometry] at v
    obtain ⟨c,hc⟩ := v
    rw [← r u c hc]
    exact j c hc
  intro h
  filter_upwards [h] with u j c hc
  rw [r u c hc]
  exact j

theorem reliable (hz : Represents q M Y Z b a z w) (ht : 0 ≤ T)
    (h : Matches q M Y Z b a T η z D) (u : Vec) :
    |Entropy.rise (level b T) (w (place T u))-clean D u| ≤ η := by
  have r : Continuous (fun v => w (place T v)) := hz.curve.continuous.comp (continuous_place T)
  have hL := one_pos.trans_le (level_one b ht)
  have p (x : Vec) := Entropy.product_pos hL
    (Icc_subset_Icc_right (top_mem T).2 (terminal_range hz.curve ht (x := place T x) rfl))
  have j := Entropy.product_pos hL (u := 0) ⟨le_rfl,by norm_num⟩
  apply clean_bound _ ((observation q M Y Z hz ht D η).mp h)
  exact (((continuous_const.add r).mul (continuous_const.add (continuous_const.sub r))).div_const
    _).log (fun v => (div_pos (p v) j).ne')

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

def recover (b T η : ℝ) (D : Vec → ℝ) (x : X) :=
  midpoint (level b T) (clock T) η (clock T-clock (x 0)) (labelWeight b M q.Q x)
    (rate (x 0)) (clean D (spatial (line b M x T)))

def estimateFields (b a T η : ℝ) (D : Vec → ℝ) :=
  Selection.shifted q M Y Z b a (infer q M b T η D) (recover q M b T η D)

theorem recover_congr (b T η : ℝ) {E : Vec → ℝ} (h : D =ᵐ[volume] E) :
    recover q M b T η D = recover q M b T η E := by
  funext x
  unfold recover
  rw [clean_congr h]

theorem estimate_congr (b a T η : ℝ) {E : Vec → ℝ} (h : D =ᵐ[volume] E) :
    estimateFields q M Y Z b a T η D = estimateFields q M Y Z b a T η E := by
  rw [estimateFields,estimateFields,infer_congr _ _ _ _ _ h,recover_congr _ _ _ _ _ h]

theorem data_bound (hz : Represents q M Y Z b a z w)
    (h : Matches q M Y Z b a T η z D) (ht : 0 ≤ T) (x : X) :
    let r := line b M x T
    |Entropy.rise (level b T) (w r)-clean D (spatial r)| ≤ η := by
  have j := reliable q M Y Z hz ht h (spatial (line b M x T))
  rw [show place T (spatial (line b M x T)) = line b M x T from
    place_eq (Ignition.clock b M x T)] at j
  exact j

theorem exchange_bound (hz : Represents q M Y Z b a z w)
    (h : Matches q M Y Z b a T η z D) (he : 0 ≤ η) (hx : x 0 ∈ Icc (0:ℝ) T) :
    |recover q M b T η D x-source b M q.Q 0 w x| ≤ cost (level b T) T η (x 0) := by
  have ht := hx.1.trans hx.2
  have e := track_range hz.curve (x := line b M x T) (ht.trans_eq (Ignition.clock _ _ _ _).symm)
  rw [local_terminal] at e
  rw [source_exact hz.curve hx]
  exact transfer_error (level_one b ht) (Ico_subset_Icc_self (clock_range T)) he
    (clock_lag hx) (label_range b M q.Q x) (rate_nonnegative hx.1) e (data_bound q M Y Z hz h ht x)

theorem increment_bound_all (hz : Represents q M Y Z b a z w)
    (h : Matches q M Y Z b a T η z D) (he : 0 ≤ η) (hx : x 0 ∈ Icc (0:ℝ) T) :
    let m := infer q M b T η D x
    m ∈ Icc 0 (Entropy.limit b M q.Q x) ∧ |m-w x| ≤ width b T η := by
  let r := line b M x T
  have ht := hx.1.trans hx.2
  have h₀ : r 0 = T := Ignition.clock _ _ _ _
  have h₁ := one_pos.trans_le (level_one b ht)
  have g := track_range hz.curve (x := r) (ht.trans_eq h₀.symm)
  have p := Entropy.estimate_global h₁ le_rfl (top_mem T) (cap_range q M ht h₀)
    he g (data_bound q M Y Z hz h ht x)
  have p₁ := Entropy.estimate_range h₁ (Entropy.limit_bound b M q.Q r) η (clean D (spatial r))
  have l := clock_mono (hz.curve.along x) hx.1 ht hx.2
  rw [here] at l
  refine ⟨back_range (Trigger.amp_bounds _ _ _ _).1 l p₁,?_⟩
  rw [back_exact hz.curve hx]
  exact (back_gain (sub_nonneg.mpr l) p₁.1 g.1).trans p

theorem joint_recovery (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η) (hz : Model q M Y Z b a z)
    (h : Matches q M Y Z b a T η z D) (c : Bool) (hy : x ∈ closure (z.geo.cell c))
    (hx : x 0 ∈ Icc (0:ℝ) T) :
    Selection.SiteBound z (estimateFields q M Y Z b a T η D) c x
      (width b T η) (cost (level b T) T η (x 0)) := by
  obtain ⟨w,hw⟩ := represents q M Y Z hb ha hz
  have e := exchange_bound q M Y Z hw h he hx
  have a₁ := increment_bound_all q M Y Z hw h he hx
  have p := Icc_subset_Icc_right (a:=(0:ℝ)) (Entropy.limit_bound b M q.Q x).2
  rw [abs_sub_comm] at e
  apply Selection.site_congr (hw.fields c x hy)
  exact Selection.site_estimate q M Y Z a c hx.1
    (p (track_range hw.curve hx.1)) (p a₁.1) (by rw [abs_sub_comm];exact a₁.2) e

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


theorem unit_ratio (hu : u ∈ Icc 0 v) : ∃ k ∈ Icc (0:ℝ) 1, k*v=u := by
  rcases (hu.1.trans hu.2).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [h,hu.1,hu.2]⟩
  exact ⟨_,⟨div_nonneg hu.1 h.le,div_le_one_of_le₀ hu.2 h.le⟩,div_mul_cancel₀ _ h.ne'⟩

theorem rescaled_reading (h : 1 ≤ B) (hu : u ∈ Icc (0:ℝ) (1/16))
    (hv : v ∈ Icc (0:ℝ) (1/16)) (hs : u ≤ v) (hk : k ∈ Icc (0:ℝ) 1)
    (hg : Entropy.rise B v - Entropy.rise B u ≤ 2*η) :
    |Entropy.rise B (k*u)-(Entropy.rise B (k*v)-η)| ≤ η := by
  have l := Entropy.scaled h hk hu hv hs
  have g (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/16)) : k*x ∈ Icc (0:ℝ) (1/2) :=
    ⟨mul_nonneg hk.1 hx.1,(mul_le_of_le_one_left hx.1 hk.2).trans (hx.2.trans (by norm_num))⟩
  have a := (Entropy.rise_strict (one_pos.trans_le h)).monotoneOn (g u hu) (g v hv)
    (mul_le_mul_of_nonneg_left hs hk.1)
  dsimp only at l
  rw [abs_le]
  constructor <;> linarith only [a,l,hg]

theorem terminal_line (b M Q : ℝ) (x : X) (T : ℝ)
    (hk : k ∈ Icc (0:ℝ) 1) (h : k*top T=u) :
    let p := wait b M Q (delay T k)
    p (line b M x T) = labelWeight b M Q x ^ 2 * u := by
  rw [← h]
  dsimp only
  rw [scaled_value _ _ _ hk (Ignition.clock _ _ _ _),local_terminal,mul_pow]
  change k * (labelWeight b M Q x ^ 2 * top T) = _
  ring

theorem terminal_power (b M Q : ℝ) (hk : k ∈ Icc (0:ℝ) 1) (h : k*top T=u)
    (ht : t ∈ Icc 0 T) :
    let p := wait b M Q (delay T k)
    source b M Q 0 p (Entropy.central M Q t) =
      2*rate t * max (Real.sqrt u-(clock T-clock t)) 0 := by
  have r : Entropy.central M Q t 0 = t := rfl
  rw [← h]
  dsimp only
  rw [source_exact (track (selected b M Q T hk)) (show Entropy.central M Q t 0 ∈ Icc 0 T from ht),
    terminal_line b M Q _ _ hk rfl,transfer,r,center_weight]
  simp

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

theorem indistinguishable (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (he : 0 ≤ η) {l n : ℝ} (hl : l ∈ Icc 0 (top T)) (hn : n ∈ Icc 0 (top T))
    (hs : l ≤ n) (hg : Entropy.rise (level b T) n - Entropy.rise (level b T) l ≤ 2*η) :
    ∃ D : Vec → ℝ, ∃ w v : Scalar,
      History b M q.Q 0 w ∧ History b M q.Q 0 v ∧
      Matches q M Y Z b a T η (flow q M Y Z b a 0 w) D ∧
      Matches q M Y Z b a T η (flow q M Y Z b a 0 v) D ∧
      w (Entropy.central M q.Q T) = l ∧ v (Entropy.central M q.Q T) = n ∧
      ∀ t ∈ Icc 0 T,
        let r := rate t
        let d := clock T-clock t
        let x := Entropy.central M q.Q t
        source b M q.Q 0 w x = 2*r*max (Real.sqrt l-d) 0 ∧
          source b M q.Q 0 v x = 2*r*max (Real.sqrt n-d) 0 := by
  obtain ⟨k,hk,el⟩ := unit_ratio hl
  obtain ⟨j,hj,en⟩ := unit_ratio hn
  let D := fun u : Vec =>
    Entropy.rise (level b T) (j*Entropy.limit b M q.Q (place T u)) - η
  have a₁ := selected b M q.Q T hk
  have a₂ := selected b M q.Q T hj
  refine ⟨D,_,_,a₁,a₂,explicit_matches q M Y Z hb ha a₁ ht ?_,
    explicit_matches q M Y Z hb ha a₂ ht ?_,?_,?_,fun t h => ?_⟩
  · intro u
    obtain ⟨s,hu,hv⟩ := unit_ratio (cap_range q M (x:=place T u) ht rfl)
    unfold D
    rw [scaled_value b M q.Q hk (T:=T) rfl,← hv,mul_left_comm k,mul_left_comm j,el,en]
    exact rescaled_reading (level_one b ht) (Icc_subset_Icc_right (cap_le T) hl)
      (Icc_subset_Icc_right (cap_le T) hn) hs hu hg
  · intro u
    unfold D
    rw [scaled_value b M q.Q hj (T:=T) rfl,sub_sub_cancel,abs_of_nonneg he]
  · rw [scaled_value b M q.Q hk (T:=T) rfl,at_center,el]
  · rw [scaled_value b M q.Q hj (T:=T) rfl,at_center,en]
  · exact ⟨terminal_power b M q.Q hk el h,terminal_power b M q.Q hj en h⟩

theorem extreme_pair (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η) (ht : t ∈ Icc 0 T) :
    ∃ D : Vec → ℝ, ∃ w v : Scalar,
      History b M q.Q 0 w ∧ History b M q.Q 0 v ∧
      Matches q M Y Z b a T η (flow q M Y Z b a 0 w) D ∧
      Matches q M Y Z b a T η (flow q M Y Z b a 0 v) D ∧
      let x := Entropy.central M q.Q t
      source b M q.Q 0 w x = 0 ∧
        source b M q.Q 0 v x = 2*cost (level b T) T η t := by
  have hu := ht.1.trans ht.2
  let d := clock T-clock t
  have j := clock_lag ht
  have g := high_spec (level_one b hu) (Ico_subset_Icc_self (clock_range T)) he j
  have u : d^2 ∈ Icc 0 (top T) := ⟨sq_nonneg _,pow_le_pow_left₀ j.1 j.2 2⟩
  obtain ⟨D,w,v,h₁,h₂,a₁,a₂,_,_,h⟩ := indistinguishable q M Y Z hb ha hu he u
    ⟨u.1.trans g.1.1,g.1.2⟩ g.1.1 g.2
  obtain ⟨e,f⟩ := h t ht
  refine ⟨D,w,v,h₁,h₂,a₁,a₂,?_,?_⟩
  · rw [e,Real.sqrt_sq j.1]
    simp [d]
  have p := (gap_range (level_one b hu) (Ico_subset_Icc_self (clock_range T)) he j).1
  unfold gap at p
  rw [f,max_eq_left p]
  unfold cost gap
  ring

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

/-- Guarantee on the actual liquid input, allowing estimators to see all
of the terminal data and to use the side of the moving interface. -/
def AtTime (b a T η t p : ℝ) (F : (Vec → ℝ) → Bool → X → ℝ) :=
  ∀ z, Model q M Y Z b a z → ∀ D, Matches q M Y Z b a T η z D →
  ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 = t → |F D c x-z.input c x liquid| ≤ p

theorem time_lower (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (ht : t ∈ Icc 0 T) {p : ℝ} {F : (Vec → ℝ) → Bool → X → ℝ}
    (h : AtTime q M Y Z b a T η t p F) : cost (level b T) T η t ≤ p := by
  obtain ⟨D,w,v,h₁,h₂,a₁,a₂,e₁,e₂⟩ := extreme_pair q M Y Z hb ha he ht
  let x := Entropy.central M q.Q t
  obtain ⟨c,hc⟩ := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover x
  rw [actual_region] at hc
  have f := h _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) h₁)) D a₁ c x hc rfl
  have g := h _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) h₂)) D a₂ c x hc rfl
  let d := pair q M Y Z b a
  unfold flow trial at f g
  rw [(Carrier.cold d _ _ c x).2.1,e₁] at f
  rw [(Carrier.cold d _ _ c x).2.1,e₂] at g
  linarith only [(abs_le.mp f).2,(abs_le.mp g).1]

theorem time_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (ht : t ∈ Icc 0 T) (p : ℝ) :
    (∃ F, AtTime q M Y Z b a T η t p F) ↔ cost (level b T) T η t ≤ p := by
  constructor
  · rintro ⟨F,h⟩
    exact time_lower q M Y Z hb ha he ht h
  intro H
  refine ⟨fun D c x => (estimateFields q M Y Z b a T η D).input c x liquid,?_⟩
  intro z hz D h c x hx e
  subst t
  rw [abs_sub_comm]
  exact ((joint_recovery q M Y Z hb ha he hz h c hx ht liquid).2.2.2).trans H

/-- One rule, all times, all components, both closed sides. For error
estimation we allow independent estimates of energy and input. -/
def Joint (b a T η r : ℝ) (p : ℝ → ℝ) (F : (Vec → ℝ) → Active.Mixed) :=
  ∀ z, Model q M Y Z b a z → ∀ D, Matches q M Y Z b a T η z D →
  ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T →
  Selection.SiteBound z (F D) c x r (p (x 0))

theorem time_slice {p : ℝ → ℝ} {F : (Vec → ℝ) → Active.Mixed}
    (h : Joint q M Y Z b a T η R p F) (ht : t ∈ Icc 0 T) :
    AtTime q M Y Z b a T η t (p t) (fun D c x => (F D).input c x liquid) := by
  intro z hz D hD c x hx ht'
  subst t
  rw [abs_sub_comm]
  exact (h z hz D hD c x hx ht liquid).2.2.2

theorem energy_lower (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    {p : ℝ → ℝ} {F : (Vec → ℝ) → Active.Mixed} (h : Joint q M Y Z b a T η R p F) :
    width b T η ≤ R := by
  obtain ⟨D,w,v,h₁,h₂,a₁,a₂,e⟩ := Onset.common_record q M Y Z hb ha ht he
  let x := Entropy.central M q.Q T
  obtain ⟨c,hc⟩ := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover x
  rw [actual_region] at hc
  have hd : x 0 ∈ Icc (0:ℝ) T := right_mem_Icc.mpr ht
  have f := (h _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) h₁))
    D a₁ c x hc hd liquid).2.1
  have g := (h _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) h₂))
    D a₂ c x hc hd liquid).2.1
  let d := pair q M Y Z b a
  unfold flow trial at f g
  rw [(Carrier.cold d _ _ c x).1] at f g
  change w x - v x = _ at e
  linarith only [(abs_le.mp f).2,(abs_le.mp g).1,e]

theorem joint_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (R : ℝ) (p : ℝ → ℝ) :
    (∃ F, Joint q M Y Z b a T η R p F) ↔
      width b T η ≤ R ∧ ∀ t ∈ Icc 0 T, cost (level b T) T η t ≤ p t := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨energy_lower q M Y Z hb ha ht he h,
      fun _ j => time_lower q M Y Z hb ha he j (time_slice q M Y Z h j)⟩
  rintro ⟨r,g⟩
  refine ⟨estimateFields q M Y Z b a T η,?_⟩
  intro z hz D h c x hx ht' i
  obtain ⟨j,e,k,l⟩ := joint_recovery q M Y Z hb ha he hz h c hx ht' i
  exact ⟨j,e.trans r,k.trans r,l.trans (g _ ht')⟩

end Kasumi.Onset.Power

end

#print axioms Kasumi.Onset.Power.transfer_mono
#print axioms Kasumi.Onset.Power.transfer_error
#print axioms Kasumi.Onset.Power.label_range
#print axioms Kasumi.Onset.Power.center_weight
#print axioms Kasumi.Onset.Power.along_amp
#print axioms Kasumi.Onset.Power.local_amp
#print axioms Kasumi.Onset.Power.local_speed
#print axioms Kasumi.Onset.Power.local_terminal
#print axioms Kasumi.Onset.Power.track_range
#print axioms Kasumi.Onset.Power.rate_nonnegative
#print axioms Kasumi.Onset.Power.source_exact
#print axioms Kasumi.Onset.Power.weak_track
#print axioms Kasumi.Onset.Power.represents
#print axioms Kasumi.Onset.Power.projected_total
#print axioms Kasumi.Onset.Power.observation
#print axioms Kasumi.Onset.Power.reliable
#print axioms Kasumi.Onset.Power.recover_congr
#print axioms Kasumi.Onset.Power.estimate_congr
#print axioms Kasumi.Onset.Power.data_bound
#print axioms Kasumi.Onset.Power.exchange_bound
#print axioms Kasumi.Onset.Power.increment_bound_all
#print axioms Kasumi.Onset.Power.joint_recovery
#print axioms Kasumi.Onset.Power.unit_ratio
#print axioms Kasumi.Onset.Power.rescaled_reading
#print axioms Kasumi.Onset.Power.terminal_line
#print axioms Kasumi.Onset.Power.terminal_power
#print axioms Kasumi.Onset.Power.indistinguishable
#print axioms Kasumi.Onset.Power.extreme_pair
#print axioms Kasumi.Onset.Power.time_lower
#print axioms Kasumi.Onset.Power.time_iff
#print axioms Kasumi.Onset.Power.time_slice
#print axioms Kasumi.Onset.Power.energy_lower
#print axioms Kasumi.Onset.Power.joint_iff
