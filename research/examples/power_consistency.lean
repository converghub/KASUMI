import power_fields

/-! WP 52. The sharp cost of returning one physical history. A transverse transition forces the full diameter for any data-consistent estimator. The early-time alternative forces the same relative factor for one physical output even without data consistency. -/
noncomputable section

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

def ConsistentEstimate (b a T η : ℝ) (F : (Vec → ℝ) → Active.Mixed) :=
  ∀ z, Model q M Y Z b a z → ∀ D, Matches q M Y Z b a T η z D →
    Model q M Y Z b a (F D) ∧ Matches q M Y Z b a T η (F D) D

theorem model_geo (hz : Model q M Y Z b a z) : z.geo = (background q M Y Z b a).geo := by
  rcases hz with h|⟨_,_,_,rfl⟩
  · exact h.rows.geometry
  rfl

theorem choose_consistent (b a T η : ℝ) :
    ∃ F, ConsistentEstimate q M Y Z b a T η F := by
  classical
  let fits := fun (D : Vec → ℝ) z =>
    Model q M Y Z b a z ∧ Matches q M Y Z b a T η z D
  let F := fun D => if h : ∃ z, fits D z then Classical.choose h else background q M Y Z b a
  refine ⟨F,?_⟩
  intro z hz D h
  have e : ∃ z, fits D z := ⟨_,hz,h⟩
  unfold F
  rw [dif_pos e]
  exact Classical.choose_spec e

theorem same_data {g : Active.Mixed} {c : Bool} {r r' s s' : ℝ}
    (hz : Selection.SiteBound z g c x r s) (hp : Selection.SiteBound p g c x r' s') :
    Selection.SiteBound z p c x (r+r') (s+s') := by
  intro i
  obtain ⟨e,d,k,m⟩ := hz i
  obtain ⟨l,u,o,n⟩ := hp i
  have sub {a b c r s : ℝ} (j : |a-c| ≤ r) (k : |b-c| ≤ s) : |a-b| ≤ r+s :=
    (abs_sub_le _ c _).trans (add_le_add j (by rw [abs_sub_comm];exact k))
  refine ⟨?_,sub d u,sub k o,sub m n⟩
  rw [l]
  exact e

theorem consistent_bound (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    {F : (Vec → ℝ) → Active.Mixed} (h : ConsistentEstimate q M Y Z b a T η F) :
    Joint q M Y Z b a T η (2*width b T η) (fun t => 2*cost (level b T) T η t) F := by
  intro z hz D hD c x hx ht
  obtain ⟨j,k⟩ := h z hz D hD
  have g : x ∈ closure ((F D).geo.cell c) := by
    rw [model_geo q M Y Z j,← model_geo q M Y Z hz]
    exact hx
  simp only [two_mul]
  exact same_data (joint_recovery q M Y Z hb ha he hz hD c hx ht)
    (joint_recovery q M Y Z hb ha he j k c g ht)

theorem central_line (b M Q t T : ℝ) :
    line b M (Entropy.central M Q t) T = Entropy.central M Q T := by
  ext i
  fin_cases i <;> simp [line,Entropy.central,Trigger.tangent,basis,Pi.single_apply]
  ring

theorem central_source {w : Scalar} (h : Track b M Q 0 w) (ht : t ∈ Icc 0 T) :
    source b M Q 0 w (Entropy.central M Q t) =
      2*rate t*max (Real.sqrt (w (Entropy.central M Q T))-(clock T-clock t)) 0 := by
  have r : Entropy.central M Q t 0 = t := rfl
  rw [source_exact h (show Entropy.central M Q t 0 ∈ Icc 0 T from ht),
    central_line,transfer,center_weight,r,one_mul,mul_one]

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable {s r i j : ℝ}

def mask (r s : ℝ) := 1-Evolve.start (1-Evolve.start (s/r))

theorem mask_smooth (r : ℝ) : ContDiff ℝ 1 (mask r) :=
  contDiff_const.sub (Evolve.start_smooth.comp (contDiff_const.sub
    (Evolve.start_smooth.comp (contDiff_id.div_const r))))

theorem mask_range (r s : ℝ) : mask r s ∈ Icc (0:ℝ) 1 := by
  have h : 0 ≤ Evolve.start (s/r) := sq_nonneg _
  have p := pow_le_pow_left₀ (le_max_right (1-Evolve.start (s/r)) 0)
    (max_le (by linarith : 1-Evolve.start (s/r) ≤ 1) zero_le_one) 2
  unfold mask
  constructor
  · exact sub_nonneg.mpr (p.trans (by norm_num))
  exact sub_le_self _ (sq_nonneg _)

theorem mask_left (hr : 0 < r) (hs : s ≤ 0) : mask r s = 0 := by
  simp [mask,Evolve.start,max_eq_right (div_nonpos_of_nonpos_of_nonneg hs hr.le)]

theorem mask_hit (hr : 0 < r) : mask r r = 1 := by
  simp [mask,Evolve.start,hr.ne']

def blendRoot (i j r s : ℝ) :=
  Real.sqrt i + (Real.sqrt j-Real.sqrt i)*mask r s

theorem blend_range (hij : i ≤ j) (r s : ℝ) :
    blendRoot i j r s ∈ Icc (Real.sqrt i) (Real.sqrt j) := by
  have h := mask_range r s
  have l := sub_nonneg.mpr (Real.sqrt_le_sqrt hij)
  unfold blendRoot
  exact ⟨le_add_of_nonneg_right (mul_nonneg l h.1),
    by linarith only [mul_le_of_le_one_right l h.2]⟩

def blend (T i j r : ℝ) (u : Vec) :=
  (1-blendRoot i j r (u 2))*amplitude T u

theorem blend_history (b M Q T r : ℝ) (hij : i ≤ j) (hj : j ≤ 1) :
    History b M Q 0 (wait b M Q (blend T i j r)) := by
  apply waiting
  · have hs := (mask_smooth r).comp (contDiff_apply ℝ ℝ (2 : Axis))
    exact (contDiff_const.sub (contDiff_const.add (contDiff_const.mul hs))).mul (amplitude_c1 T)
  intro u
  have h := (blend_range hij r (u 2)).2
  exact mul_nonneg (sub_nonneg.mpr (h.trans
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hj⟩))) (amplitude_nonneg T u)

theorem blend_left (b M Q T i j : ℝ) (hr : 0 < r) (h : x 3 ≤ 0) :
    wait b M Q (blend T i j r) x = wait b M Q (delay T i) x := by
  have z : Trigger.label b M Q x 2 = x 3 := rfl
  rw [wait,wait,blend,delay,blendRoot,z,mask_left hr h,mul_zero,add_zero]

theorem blend_hit (b M Q T i j : ℝ) (hr : 0 < r) (h : x 3 = r) :
    wait b M Q (blend T i j r) x = wait b M Q (delay T j) x := by
  have z : Trigger.label b M Q x 2 = r := h
  rw [wait,wait,blend,delay,blendRoot,z,mask_hit hr,mul_one,add_sub_cancel]

theorem blend_terminal (b M Q r : ℝ) (hi : 0 ≤ i) (hij : i ≤ j) (hx : x 0 = T) :
    wait b M Q (blend T i j r) x ∈
      Icc (i*Entropy.limit b M Q x) (j*Entropy.limit b M Q x) := by
  have h := blend_range hij r (Trigger.label b M Q x 2)
  have z := (Real.sqrt_nonneg i).trans h.1
  have p := Trigger.amp_bounds b M Q x
  have e : amplitude T (Trigger.label b M Q x) = Trigger.amp b M Q x := by rw [← hx];rfl
  let a := blendRoot i j r (Trigger.label b M Q x 2)
  rw [wait,blend,e,show Trigger.amp b M Q x - (1-a)*Trigger.amp b M Q x =
    a*Trigger.amp b M Q x by ring,Evolve.start,max_eq_left (mul_nonneg z p.1),mul_pow]
  have lo := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.1 2
  have up := pow_le_pow_left₀ z h.2 2
  rw [Real.sq_sqrt hi] at lo
  rw [Real.sq_sqrt (hi.trans hij)] at up
  exact ⟨mul_le_mul_of_nonneg_right lo (sq_nonneg _),
    mul_le_mul_of_nonneg_right up (sq_nonneg _)⟩

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable {s r i j : ℝ}

def baseSignal (b M Q T i : ℝ) (u : Vec) :=
  Entropy.rise (level b T) (i*Entropy.limit b M Q (place T u))

def jumpData (b M Q T η i j : ℝ) (u : Vec) :=
  (if u 2 ≤ 0 then baseSignal b M Q T i u else baseSignal b M Q T j u)-η

structure Adjacent (B T η i j : ℝ) : Prop where
  low : i ∈ Icc (0:ℝ) 1
  high : j ∈ Icc (0:ℝ) 1
  order : i ≤ j
  gap : Entropy.rise B (j*top T) - Entropy.rise B (i*top T) ≤ 2*η

theorem adjacent_choice {l n : ℝ} (he : 0 ≤ η)
    (hl : l ∈ Icc 0 (top T)) (hn : n ∈ Icc 0 (top T)) (hs : l ≤ n)
    (hg : Entropy.rise B n - Entropy.rise B l ≤ 2*η) :
    ∃ i j, Adjacent B T η i j ∧ i*top T=l ∧ j*top T=n := by
  rcases (top_mem T).1.eq_or_lt with h|h
  · have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    exact ⟨0,0,⟨z,z,le_rfl,by rw [sub_self];positivity⟩,
      by rw [zero_mul];linarith only [h,hl.1,hl.2],
      by rw [zero_mul];linarith only [h,hn.1,hn.2]⟩
  obtain ⟨i,hi,a⟩ := unit_ratio hl
  obtain ⟨j,hj,b⟩ := unit_ratio hn
  have u : i ≤ j := le_of_mul_le_mul_right (by rw [a,b];exact hs) h
  exact ⟨i,j,⟨hi,hj,u,by rwa [a,b]⟩,a,b⟩

theorem adjacent_gap (h : 1 ≤ B) (p : Adjacent B T η i j) (hx : u ∈ Icc 0 (top T)) :
    |Entropy.rise B (i*u)-(Entropy.rise B (j*u)-η)| ≤ η := by
  obtain ⟨s,hs,rfl⟩ := unit_ratio hx
  have h₀ := (top_mem T).1
  have g (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      a*top T ∈ Icc (0:ℝ) (1/16) :=
    ⟨mul_nonneg ha.1 h₀,(mul_le_of_le_one_left h₀ ha.2).trans (cap_le T)⟩
  rw [mul_left_comm i,mul_left_comm j]
  exact rescaled_reading h (g i p.low) (g j p.high) (mul_le_mul_of_nonneg_right p.order h₀) hs p.gap

theorem within_gap (h : 1 ≤ B) (p : Adjacent B T η i j)
    (hx : u ∈ Icc 0 (top T)) (hv : v ∈ Icc (i*u) (j*u)) :
    |Entropy.rise B v-(Entropy.rise B (j*u)-η)| ≤ η := by
  have a := adjacent_gap h p hx
  have l := mul_nonneg p.low.1 hx.1
  have r := (mul_le_of_le_one_left hx.1 p.high.2).trans (hx.2.trans (top_mem T).2)
  have q := (Entropy.rise_strict (one_pos.trans_le h)).monotoneOn
  have f : v ∈ Icc (0:ℝ) (1/2) := ⟨l.trans hv.1,hv.2.trans r⟩
  have m := q ⟨l,hv.1.trans f.2⟩ f hv.1
  have n := q f ⟨f.1.trans hv.2,r⟩ hv.2
  rw [abs_le]
  constructor <;> linarith only [m,n,(abs_le.mp a).1]


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

theorem blend_matches (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (p : Adjacent (level b T) T η i j) (hr : 0 < r) :
    Matches q M Y Z b a T η (flow q M Y Z b a 0 (wait b M q.Q (blend T i j r)))
      (jumpData b M q.Q T η i j) := by
  apply explicit_matches q M Y Z hb ha (blend_history b M q.Q T r p.order p.high.2) ht
  intro u
  unfold jumpData baseSignal
  split
  next g =>
    have hx : place T u 3 ≤ 0 := g
    rw [blend_left _ _ _ _ _ _ hr hx,scaled_value _ _ _ p.low (T:=T) rfl,
      sub_sub_cancel,abs_of_nonneg he]
  exact within_gap (level_one b ht) p (cap_range q M ht rfl)
    (blend_terminal b M q.Q r p.low.1 p.order rfl)

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

open scoped Topology
variable {s r i j : ℝ}

def sectionSpace (M Q t s : ℝ) : Vec := ![M*t-Q,0,s]
def cut (M Q t s : ℝ) := place t (sectionSpace M Q t s)

theorem cut_middle (M Q t : ℝ) : cut M Q t 0 = Entropy.central M Q t := rfl

theorem space_continuous (M Q t : ℝ) : Continuous (sectionSpace M Q t) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [sectionSpace] <;> fun_prop

theorem cut_continuous (M Q t : ℝ) : Continuous (cut M Q t) :=
  (continuous_place t).comp (space_continuous M Q t)

theorem extend_left {f g : Vec → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ u ∂volume, u 2 < 0 → f u ≤ g u) (M Q t : ℝ) :
    f (sectionSpace M Q t 0) ≤ g (sectionSpace M Q t 0) := by
  have a : ∀ u : Vec, u 2 < 0 → f u ≤ g u := by
    intro u hu
    by_contra! e
    let w := {u : Vec | u 2 < 0} ∩ {u | g u < f u}
    have hw : IsOpen w := (isOpen_lt (continuous_apply _) continuous_const).inter (isOpen_lt hg hf)
    have h₀ : ∀ᵐ x ∂volume, x ∉ w := by
      filter_upwards [h] with x hx hi
      exact not_le.mpr hi.2 (hx hi.1)
    exact (hw.measure_pos volume ⟨u,hu,e⟩).ne' (measure_zero_iff_ae_nmem.mpr h₀)
  have j : Tendsto (sectionSpace M Q t) (𝓝[<] 0) (𝓝 (sectionSpace M Q t 0)) :=
    (space_continuous _ _ _).continuousAt.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (hf.continuousAt.tendsto.comp j) (hg.continuousAt.tendsto.comp j)
  filter_upwards [self_mem_nhdsWithin] with r hr using a _ hr

theorem extend_right {f : X → ℝ} (hf : Continuous f) (M Q t : ℝ)
    (h : ∀ r : ℝ, 0 < r → f (cut M Q t r) ≤ s) :
    f (Entropy.central M Q t) ≤ s := by
  have j : Tendsto (cut M Q t) (𝓝[>] 0) (𝓝 (cut M Q t 0)) :=
    (cut_continuous _ _ _).continuousAt.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto (hf.continuousAt.tendsto.comp j)
  filter_upwards [self_mem_nhdsWithin] with r hr using h _ hr


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

theorem pinned (ht : 0 ≤ T) (p : Adjacent (level b T) T η i j)
    (hz : Represents q M Y Z b a z w)
    (h : Matches q M Y Z b a T η z (jumpData b M q.Q T η i j)) :
    w (Entropy.central M q.Q T) ≤ i*top T := by
  let v := wait b M q.Q (delay T i)
  have g : ∀ᵐ u : Vec ∂volume, u 2 < 0 → w (place T u) ≤ v (place T u) := by
    filter_upwards [(observation q M Y Z hz ht _ _).mp h] with u hu hs
    rw [jumpData,if_pos hs.le,baseSignal] at hu
    have e := cap_range q M (b:=b) (x:=place T u) ht rfl
    have c := Icc_subset_Icc_right (a:=(0:ℝ)) (top_mem T).2
      (terminal_range hz.curve ht (x:=place T u) rfl)
    have l : i*Entropy.limit b M q.Q (place T u) ∈ Icc (0:ℝ) (1/2) :=
      ⟨mul_nonneg p.low.1 e.1,(mul_le_of_le_one_left e.1 p.low.2).trans
        (e.2.trans (top_mem T).2)⟩
    unfold v
    rw [scaled_value b M q.Q p.low (T:=T) rfl]
    by_contra! e
    have f := Entropy.rise_strict (one_pos.trans_le (level_one b ht)) l c e
    linarith only [f,(abs_le.mp hu).2]
  have t := extend_left (hz.curve.continuous.comp (continuous_place T))
    ((selected b M q.Q T p.low).smooth.continuous.comp (continuous_place T)) g M q.Q T
  change w (Entropy.central M q.Q T) ≤ wait b M q.Q (delay T i) (Entropy.central M q.Q T) at t
  rwa [scaled_value _ _ _ p.low (T:=T) rfl,at_center] at t

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

open scoped Topology
variable {s r i j : ℝ}

variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}
variable {F : (Vec → ℝ) → Active.Mixed} {P : ℝ → ℝ}

theorem against_history (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : History b M q.Q 0 w)
    (hD : Matches q M Y Z b a T η (flow q M Y Z b a 0 w) D)
    (hz : Represents q M Y Z b a (F D) v)
    (h : Joint q M Y Z b a T η R P F) (hx : x 0 ∈ Icc (0:ℝ) T) :
    |w x-v x| ≤ R ∧ |source b M q.Q 0 w x-source b M q.Q 0 v x| ≤ P (x 0) := by
  obtain ⟨c,hc⟩ := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover x
  rw [actual_region] at hc
  have hs := h _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) hw)) D hD c x hc hx liquid
  have j : x ∈ closure ((F D).geo.cell c) := by rw [hz.geometry]; exact hc
  have e := hz.fields c x j liquid
  have a₁ := hs.2.1
  have a₂ := hs.2.2.2
  rw [e.2.1] at a₁
  rw [e.2.2.2] at a₂
  unfold flow trial at a₁ a₂
  let d := pair q M Y Z b a
  rw [(Carrier.cold d _ _ c x).1,(Carrier.cold d _ _ c x).1,add_sub_add_left_eq_sub] at a₁
  rw [(Carrier.cold d _ _ c x).2.1,(Carrier.cold d _ _ c x).2.1,add_sub_add_left_eq_sub] at a₂
  exact ⟨a₁,a₂⟩

theorem right_edge (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η) (ht : t ∈ Icc 0 T)
    (p : Adjacent (level b T) T η i j)
    (hz : Represents q M Y Z b a (F (jumpData b M q.Q T η i j)) w)
    (h : Joint q M Y Z b a T η R P F) :
    let v := wait b M q.Q (delay T j)
    let x := Entropy.central M q.Q t
    |v x-w x| ≤ R ∧ |source b M q.Q 0 v x-source b M q.Q 0 w x| ≤ P t := by
  let v := wait b M q.Q (delay T j)
  have hv := selected b M q.Q T p.high
  have z : ∀ r : ℝ, 0 < r →
      let x := cut M q.Q t r
      |v x-w x| ≤ R ∧ |source b M q.Q 0 v x-source b M q.Q 0 w x| ≤ P t := by
    intro r hr x
    have l := blend_history b M q.Q T r p.order p.high.2
    have k := blend_matches q M Y Z hb ha (ht.1.trans ht.2) he p hr
    have e := against_history q M Y Z hb ha l k hz h (x:=x) ht
    have a : wait b M q.Q (blend T i j r) x = v x := blend_hit _ _ _ _ _ _ hr rfl
    unfold Ignition.source at e ⊢
    rw [a] at e
    exact e
  have cs : Continuous (source b M q.Q 0 w) :=
    Selection.applied_continuous b (Trigger.law_continuous _ _ _ _) hz.curve.continuous
  refine ⟨extend_right (hv.smooth.continuous.sub hz.curve.continuous).abs M q.Q t ?_,
    extend_right ((source_continuous hv.smooth b M q.Q 0).sub cs).abs M q.Q t ?_⟩
  · exact fun r hr => (z r hr).1
  exact fun r hr => (z r hr).2

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

open scoped Topology
variable {s r i j : ℝ}

variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}
variable {F : (Vec → ℝ) → Active.Mixed} {P : ℝ → ℝ}

theorem forced_band (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (h : Joint q M Y Z b a T η R P F) (f : ConsistentEstimate q M Y Z b a T η F)
    {l n : ℝ} (hl : l ∈ Icc 0 (top T)) (hn : n ∈ Icc 0 (top T)) (hs : l ≤ n)
    (hg : Entropy.rise (level b T) n - Entropy.rise (level b T) l ≤ 2*η) :
    n-l ≤ R ∧ ∀ t ∈ Icc 0 T,
      let d := clock T-clock t
      2*rate t*(max (Real.sqrt n-d) 0 - max (Real.sqrt l-d) 0) ≤ P t := by
  obtain ⟨i,j,p,ei,ej⟩ := adjacent_choice he hl hn hs hg
  have e := blend_history b M q.Q T 1 p.order p.high.2
  obtain ⟨z,u⟩ := f _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) e))
    _ (blend_matches q M Y Z hb ha ht he p zero_lt_one)
  obtain ⟨w,r⟩ := represents q M Y Z hb ha z
  have a₁ := pinned q M Y Z ht p r u
  rw [ei] at a₁
  constructor
  · have l := (right_edge q M Y Z hb ha he (right_mem_Icc.mpr ht) p r h).1
    rw [scaled_value b M q.Q p.high (T:=T) rfl,at_center,ej] at l
    linarith only [a₁,(abs_le.mp l).2]
  intro t j₁ d
  have l := (right_edge q M Y Z hb ha he j₁ p r h).2
  rw [terminal_power b M q.Q p.high ej j₁,central_source M r.curve j₁] at l
  have y := mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_right (Real.sqrt_le_sqrt a₁) d) (le_refl (0:ℝ)))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (rate_nonnegative j₁.1))
  rw [mul_sub]
  exact le_trans (sub_le_sub_left y _) (abs_le.mp l).2

theorem consistent_lower (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (h : Joint q M Y Z b a T η R P F) (f : ConsistentEstimate q M Y Z b a T η F) :
    2*width b T η ≤ R ∧ ∀ t ∈ Icc 0 T, 2*cost (level b T) T η t ≤ P t := by
  have H := level_one b ht
  have G := one_pos.trans_le H
  constructor
  · obtain ⟨l,_,_,_,e⟩ := Entropy.worst G (top_mem T) he
    rw [width,← e]
    exact (forced_band q M Y Z hb ha ht he h f l ⟨(top_mem T).1,le_rfl⟩ l.2
      (Entropy.left_gap G (top_mem T) he)).1
  intro t h₁
  have j := clock_lag h₁
  have g := high_spec H (Ico_subset_Icc_self (clock_range T)) he j
  have u : (clock T-clock t)^2 ∈ Icc 0 (top T) := ⟨sq_nonneg _,pow_le_pow_left₀ j.1 j.2 2⟩
  have l := (forced_band q M Y Z hb ha ht he h f u
    ⟨u.1.trans g.1.1,g.1.2⟩ g.1.1 g.2).2 t h₁
  have y := (attained H (Ico_subset_Icc_self (clock_range T)) he j).2.2.2
  dsimp only at l y
  rw [y,mul_assoc] at l
  exact l

theorem consistent_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ η)
    (R : ℝ) (P : ℝ → ℝ) :
    (∃ F, ConsistentEstimate q M Y Z b a T η F ∧ Joint q M Y Z b a T η R P F) ↔
      2*width b T η ≤ R ∧ ∀ t ∈ Icc 0 T, 2*cost (level b T) T η t ≤ P t := by
  constructor
  · rintro ⟨F,f,h⟩
    exact consistent_lower q M Y Z hb ha ht he h f
  rintro ⟨r,g⟩
  obtain ⟨F,f⟩ := choose_consistent q M Y Z b a T η
  refine ⟨F,f,?_⟩
  intro z hz D h c x hx ht' i
  obtain ⟨j,e,k,l⟩ := consistent_bound q M Y Z hb ha he f z hz D h c x hx ht' i
  exact ⟨j,e.trans r,k.trans r,l.trans (g _ ht')⟩

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

open scoped Topology
variable {s r i j : ℝ}

theorem starts_capped (h : 1 ≤ B) (hT : 0 < T) (he : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 T ∧ cost B T η t = rate t * clock t ∧
      0 < cost B T η t := by
  have h₀ : Tendsto (fun t : ℝ => clock T-clock t) (𝓝[>] 0) (𝓝 (clock T)) := by
    have e := ((clock_derivative 0).continuousAt.tendsto.const_sub (clock T)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa only [show clock 0=0 by norm_num [clock],sub_zero] using e
  have k := (signal_derivative h (clock_box T)).continuousAt.tendsto.comp h₀
  have m := k.eventually (lt_mem_nhds (show signal B (clock T)-2*η < signal B (clock T) by linarith))
  filter_upwards [Ioc_mem_nhdsGT hT,m] with t ht hr
  change signal B (clock T)-2*η < signal B (clock T-clock t) at hr
  have g := clock_lag (Ioc_subset_Icc_self ht)
  have l := (gap_range h (clock_box T) he.le g).2
  rw [sub_sub_cancel] at l
  have j : clock t ≤ gap B (clock T) η (clock T-clock t) := by
    rw [gap_le_iff h (clock_box T) he.le g (clock_range t).1,sub_add_cancel]
    exact ⟨le_rfl,by unfold signal at hr;linarith only [hr]⟩
  refine ⟨ht,?_,?_⟩ <;> rw [cost,le_antisymm l j]
  exact mul_pos (rate_pos ht.1) (clock_pos ht.1)

theorem initial_power_limit (h : 1 ≤ B) (hT : 0 < T) (he : 0 < η) :
    Tendsto (fun t => cost B T η t / t^3) (𝓝[>] (0:ℝ)) (𝓝 (1/8)) := by
  have f : ContinuousAt (fun t : ℝ => 1/(8*(1+t^2)^3)) 0 := by fun_prop (disch:=positivity)
  have e : Tendsto (fun t : ℝ => 1/(8*(1+t^2)^3)) (𝓝[>] 0) (𝓝 (1/8)) := by
    simpa using f.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply e.congr'
  filter_upwards [starts_capped h hT he] with t ht
  rw [ht.2.1,rate,clock]
  have h' := ht.1.1.ne'
  field_simp
  ring

theorem left_strict (h : 1 ≤ B) (hT : 0 < T) (he : 0 < η) :
    Entropy.left B (top T) η < top T := by
  have ho : 0 < top T := pow_pos (clock_pos hT) 2
  have H := one_pos.trans_le h
  obtain ⟨e,s⟩ := Entropy.left_spec H (top_mem T) he.le
  apply lt_of_le_of_ne e.2
  intro k
  rw [k] at s
  have j := Entropy.rise_strict H ⟨le_rfl,by norm_num⟩ (top_mem T) ho
  rw [Entropy.rise_zero H] at j
  exact (max_lt j (by linarith : Entropy.rise B (top T)-2*η < Entropy.rise B (top T))).ne s.symm

theorem waits_near_zero {w : Scalar} (h : Track b M Q 0 w) (hT : 0 < T)
    (p : w (Entropy.central M Q T) < top T) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), source b M Q 0 w (Entropy.central M Q t)=0 := by
  have e : Real.sqrt (w (Entropy.central M Q T)) < clock T :=
    (Real.sqrt_lt (track_range h (x:=Entropy.central M Q T) hT.le).1 (clock_pos hT).le).mpr p
  have k := ((clock_derivative 0).continuousAt.tendsto.const_sub (clock T)).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [show clock 0 = 0 by norm_num [clock],sub_zero] at k
  filter_upwards [Ioc_mem_nhdsGT hT,k.eventually (lt_mem_nhds e)] with t ht j
  rw [central_source M h (Ioc_subset_Icc_self ht),max_eq_right (sub_nonpos.mpr j.le),mul_zero]

theorem no_wait {w : Scalar} (h : Track b M Q 0 w) (ht : t ∈ Icc 0 T)
    (p : w (Entropy.central M Q T) = top T) :
    source b M Q 0 w (Entropy.central M Q t) = 2*(rate t*clock t) := by
  rw [central_source M h ht,p,show top T=(clock T)^2 by rfl,Real.sqrt_sq (clock_range T).1,
    sub_sub_cancel,max_eq_left (clock_range t).1,mul_assoc]

end Kasumi.Onset.Power

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}

open scoped Topology
variable {s r i j : ℝ}

variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}
variable {F : (Vec → ℝ) → Active.Mixed} {P : ℝ → ℝ}

/-- The output must be a single solution of the model whenever a genuine
input record is supplied. Agreement with that record is not required. -/
def Physical (b a T η : ℝ) (F : (Vec → ℝ) → Active.Mixed) :=
  ∀ z, Model q M Y Z b a z → ∀ D, Matches q M Y Z b a T η z D → Model q M Y Z b a (F D)

def InputBound (b a T η : ℝ) (P : ℝ → ℝ) (F : (Vec → ℝ) → Active.Mixed) :=
  ∀ t ∈ Icc 0 T, AtTime q M Y Z b a T η t (P t) (fun D c x => (F D).input c x liquid)

theorem output_comparison (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : History b M q.Q 0 w)
    (hD : Matches q M Y Z b a T η (flow q M Y Z b a 0 w) D)
    (hz : Represents q M Y Z b a (F D) v) (h : InputBound q M Y Z b a T η P F)
    (ht : t ∈ Icc 0 T) :
    let x := Entropy.central M q.Q t
    |source b M q.Q 0 v x-source b M q.Q 0 w x| ≤ P t := by
  intro x
  obtain ⟨c,hc⟩ := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover x
  rw [actual_region] at hc
  have hs := h _ ht _ (.inl (closed q M Y Z hb ha le_rfl (by norm_num) hw)) D hD c x hc rfl
  have j : x ∈ closure ((F D).geo.cell c) := by rw [hz.geometry]; exact hc
  dsimp only at hs
  rw [(hz.fields c x j liquid).2.2.2] at hs
  unfold flow trial at hs
  let d := pair q M Y Z b a
  rwa [(Carrier.cold d _ _ c x).2.1,(Carrier.cold d _ _ c x).2.1,add_sub_add_left_eq_sub] at hs

theorem early_loss (hb : 0 ≤ b) (ha : 0 ≤ a) (hT : 0 < T) (he : 0 < η)
    (g : Physical q M Y Z b a T η F) (h : InputBound q M Y Z b a T η P F) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < cost (level b T) T η t ∧ 2*cost (level b T) T η t ≤ P t := by
  have H := level_one b hT.le
  have u := one_pos.trans_le H
  have v := (Entropy.left_spec u (top_mem T) he.le).1
  obtain ⟨D,w,y,hw,hy,m,n,lo,hi,_⟩ := indistinguishable q M Y Z hb ha hT.le he.le
    v ⟨(top_mem T).1,le_rfl⟩ v.2 (Entropy.left_gap u (top_mem T) he.le)
  obtain ⟨z,r⟩ := represents q M Y Z hb ha (g _ (.inl (closed q M Y Z hb ha le_rfl
    (by norm_num) hw)) D m)
  have f := waits_near_zero (track hw) hT (lo.trans_lt (left_strict H hT he))
  have k := starts_capped H hT he
  rcases (terminal_range r.curve hT.le (x:=Entropy.central M q.Q T) rfl).2.lt_or_eq with a₁|a₁
  · filter_upwards [k,waits_near_zero r.curve hT a₁] with t ht ht'
    have a := Ioc_subset_Icc_self ht.1
    have e := output_comparison q M Y Z hb ha hy n r h a
    dsimp only at e
    rw [ht',no_wait (track hy) a hi,← ht.2.1,zero_sub,abs_neg] at e
    exact ⟨ht.2.2,(le_abs_self _).trans e⟩
  filter_upwards [k,f] with t ht ht'
  have a := Ioc_subset_Icc_self ht.1
  have e := output_comparison q M Y Z hb ha hw m r h a
  dsimp only at e
  rw [ht',no_wait r.curve a a₁,← ht.2.1,sub_zero] at e
  exact ⟨ht.2.2,(le_abs_self _).trans e⟩

theorem physical_factor (hb : 0 ≤ b) (ha : 0 ≤ a) (hT : 0 < T) (he : 0 < η)
    (K : ℝ) :
    (∃ F, Physical q M Y Z b a T η F ∧
      InputBound q M Y Z b a T η (fun t => K*cost (level b T) T η t) F) ↔ 2 ≤ K := by
  constructor
  · rintro ⟨F,f,h⟩
    obtain ⟨t,g,e⟩ := (early_loss q M Y Z hb ha hT he f h).exists
    exact le_of_mul_le_mul_right e g
  intro h
  obtain ⟨F,f⟩ := choose_consistent q M Y Z b a T η
  refine ⟨F,fun z hz D hd => (f z hz D hd).1,?_⟩
  intro t ht z hz D hD c x hx e
  have g := time_slice q M Y Z (consistent_bound q M Y Z hb ha he.le f) ht z hz D hD c x hx e
  have j := (gap_range (level_one b hT.le) (clock_box T) he.le (clock_lag ht)).1
  exact g.trans (mul_le_mul_of_nonneg_right h (mul_nonneg (rate_nonnegative ht.1) j))

end Kasumi.Onset.Power

end

#print axioms Kasumi.Onset.Power.model_geo
#print axioms Kasumi.Onset.Power.choose_consistent
#print axioms Kasumi.Onset.Power.same_data
#print axioms Kasumi.Onset.Power.consistent_bound
#print axioms Kasumi.Onset.Power.central_line
#print axioms Kasumi.Onset.Power.central_source
#print axioms Kasumi.Onset.Power.mask_smooth
#print axioms Kasumi.Onset.Power.mask_range
#print axioms Kasumi.Onset.Power.mask_left
#print axioms Kasumi.Onset.Power.mask_hit
#print axioms Kasumi.Onset.Power.blend_range
#print axioms Kasumi.Onset.Power.blend_history
#print axioms Kasumi.Onset.Power.blend_left
#print axioms Kasumi.Onset.Power.blend_hit
#print axioms Kasumi.Onset.Power.blend_terminal
#print axioms Kasumi.Onset.Power.adjacent_choice
#print axioms Kasumi.Onset.Power.adjacent_gap
#print axioms Kasumi.Onset.Power.within_gap
#print axioms Kasumi.Onset.Power.blend_matches
#print axioms Kasumi.Onset.Power.cut_middle
#print axioms Kasumi.Onset.Power.space_continuous
#print axioms Kasumi.Onset.Power.cut_continuous
#print axioms Kasumi.Onset.Power.extend_left
#print axioms Kasumi.Onset.Power.extend_right
#print axioms Kasumi.Onset.Power.pinned
#print axioms Kasumi.Onset.Power.against_history
#print axioms Kasumi.Onset.Power.right_edge
#print axioms Kasumi.Onset.Power.forced_band
#print axioms Kasumi.Onset.Power.consistent_lower
#print axioms Kasumi.Onset.Power.consistent_iff
#print axioms Kasumi.Onset.Power.starts_capped
#print axioms Kasumi.Onset.Power.initial_power_limit
#print axioms Kasumi.Onset.Power.left_strict
#print axioms Kasumi.Onset.Power.waits_near_zero
#print axioms Kasumi.Onset.Power.no_wait
#print axioms Kasumi.Onset.Power.output_comparison
#print axioms Kasumi.Onset.Power.early_loss
#print axioms Kasumi.Onset.Power.physical_factor
