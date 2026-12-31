import carrier
import trigger
import EvolveDelay

/-! WP 48. Initiation times for a constitutive exchange between two moving constituents. -/
noncomputable section

/-! An irreversible two-temperature law. The right hand side uses
only the local state and a prescribed nonnegative conductance factor. -/
namespace Kasumi.Ignition
open Coupled General MeasureTheory Set

def base (b : ℝ) (x : X) := 1+b^2*x 0
def source (b U Q δ : ℝ) (w : Scalar) (x : X) :=
  Trigger.law b U Q δ x (base b x + w x) (base b x + (1-w x))

structure History (b U Q δ : ℝ) (w : Scalar) : Prop where
  smooth : ContDiff ℝ 1 w
  initial : ∀ x : X, x 0 = 0 → w x = 0
  wall : ∀ x, Trigger.wall b U Q x → w x = 0
  balance : ∀ x, Carrier.rate b U w x = source b U Q δ w x

variable {b U Q δ : ℝ} {w : Scalar}

theorem base_pos {x : X} (ht : 0 ≤ x 0) : 0 < base b x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) ht)

theorem active_source (b U Q : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1/4) :
    source b U Q δ (Trigger.path b U Q δ) = Trigger.power b U Q δ :=
  funext fun x => Trigger.law_active b U Q hd hu x (base b x)

theorem active (b U Q : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1/4) :
    History b U Q δ (Trigger.path b U Q δ) where
  smooth := Trigger.path_c1 b U Q δ
  initial _ hx := Trigger.path_trace b U Q δ (.inl hx)
  wall _ hx := Trigger.path_trace b U Q δ (.inr hx)
  balance x := by
    rw [active_source b U Q hd hu]
    exact Trigger.path_rate b U Q δ x

theorem at_rest (b U Q : ℝ) (hd : 0 ≤ δ) :
    source b U Q δ 0 = fun x => 2*Trigger.speed b U Q x*δ := by
  funext x
  simpa only [source,Pi.zero_apply,add_zero,sub_zero] using
    Trigger.law_stopped b U Q hd x (base b x)

theorem stopped (b U Q : ℝ) : History b U Q 0 0 where
  smooth := contDiff_const
  initial _ _ := rfl
  wall _ _ := rfl
  balance x := by
    rw [at_rest b U Q le_rfl]
    simp [Carrier.rate,dx,Pi.zero_def]

theorem source_continuous (hw : ContDiff ℝ 1 w) (b U Q δ : ℝ) :
    Continuous (source b U Q δ w) := by
  have hb : Continuous (base b) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  let f : X → X × ℝ × ℝ := fun x => (x,base b x+w x,base b x+(1-w x))
  have cf : Continuous f := continuous_id.prodMk
    ((hb.add hw.continuous).prodMk (hb.add (continuous_const.sub hw.continuous)))
  have c := (Trigger.law_continuous b U Q δ).comp cf
  simp only [Function.comp_def, f] at c
  unfold source
  exact c

/-- Clock time on the shear trajectory through x. -/
def line (b U : ℝ) (x : X) (t : ℝ) := x + (t-x 0) • Trigger.tangent b U x

theorem here (b U : ℝ) (x : X) : line b U x (x 0) = x := by simp [line]

theorem clock (b U : ℝ) (x : X) (t : ℝ) : line b U x t 0 = t := by
  simp +decide [line,Trigger.tangent,basis,Pi.single_apply]

theorem keep (b U Q : ℝ) (x : X) (t : ℝ) :
    Trigger.label b U Q (line b U x t) = Trigger.label b U Q x :=
  Trigger.label_along b U Q x _

theorem along_line (b U : ℝ) (hw : ContDiff ℝ 1 w) (x : X) (t : ℝ) :
    HasDerivAt (fun s => w (line b U x s))
      (Carrier.rate b U w (line b U x t)) t := by
  have e : HasDerivAt (line b U x) (Trigger.tangent b U x) t := by
    simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const (x 0)).smul_const
      (Trigger.tangent b U x)).const_add x)
  have ht : line b U x t 2 = x 2 := by
    simp +decide [line,Trigger.tangent,basis,Pi.single_apply]
  refine ((hw.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t e).congr_deriv ?_
  simp only [Trigger.tangent,Carrier.rate,dx,map_add,map_smul,smul_eq_mul,ht]

theorem clock_rate (b U Q : ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun s => Trigger.amp b U Q (line b U x s))
      (Trigger.speed b U Q (line b U x t)) t :=
  (along_line b U (Trigger.amp_c1 b U Q) x t).congr_deriv (Trigger.amp_rate b U Q _)

end Kasumi.Ignition

namespace Kasumi.Ignition
open Set

/-! Classification on a material line with a monotone, bounded clock. -/

def current (δ v y : ℝ) :=
  2*v*Real.sqrt (δ^2 + min 1 (max y 0)) * min 1 (max 0 (2*(1-2*y)))

structure Branch (δ : ℝ) (a v y : ℝ → ℝ) : Prop where
  zero : a 0 = 0
  start : y 0 = 0
  box : ∀ s, s ≥ 0 → a s ∈ Icc (0:ℝ) (1/4)
  speed : ∀ s, s ≥ 0 → 0 ≤ v s
  da : ∀ s, s ≥ 0 → HasDerivAt a (v s) s
  dy : ∀ s, s ≥ 0 → HasDerivAt y (current δ (v s) (y s)) s

variable {a v y : ℝ → ℝ} {δ t : ℝ}

theorem current_nonnegative (δ y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ current δ v y := by
  unfold current
  positivity

theorem current_upper (δ : ℝ) {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) :
    current δ v y ≤ 2*v*Real.sqrt (δ^2+y) := by
  unfold current
  rw [max_eq_left hy]
  apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add le_rfl (min_le_right _ _))) (by positivity)

theorem current_eq (δ v : ℝ) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 3/16) :
    current δ v y = 2*v*Real.sqrt (δ^2+y) := by
  unfold current
  rw [max_eq_left hy,min_eq_right (show y ≤ 1 by linarith),
    min_eq_left (le_trans (by linarith only [hu] : (1:ℝ) ≤ 2*(1-2*y))
      (le_max_right _ _)),mul_one]

theorem clock_mono (h : Branch δ a v y) : MonotoneOn a (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun s hs => (h.da s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h.da s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => h.speed s (interior_subset hs))

theorem increasing (h : Branch δ a v y) : MonotoneOn y (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun s hs => (h.dy s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h.dy s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => current_nonnegative _ _ (h.speed s (interior_subset hs)))

theorem nonnegative (h : Branch δ a v y) (ht : 0 ≤ t) : 0 ≤ y t :=
  h.start.symm.trans_le (increasing h (left_mem_Ici) ht ht)

/-- Moving the square root away from zero avoids differentiating a
singular function at the first activation time. -/
theorem upper_aux (h : Branch δ a v y) (hd : 0 ≤ δ) {e : ℝ} (he : δ < e)
    (ht : 0 ≤ t) : y t ≤ (a t)^2+2*e*a t := by
  let f := fun s => Real.sqrt (e^2+y s) - a s
  let g := fun s => current δ (v s) (y s)/(2*Real.sqrt (e^2+y s)) - v s
  have pos (s) (hs : 0 ≤ s) := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (hd.trans_lt he)) (nonnegative h hs)
  have df (s) (hs : 0 ≤ s) : HasDerivAt f (g s) s :=
    (((h.dy s hs).const_add (e^2)).sqrt (pos s hs).ne').sub (h.da s hs)
  have neg (s) (hs : 0 ≤ s) : g s ≤ 0 := by
    refine sub_nonpos.mpr ((div_le_iff₀ (mul_pos zero_lt_two
      (Real.sqrt_pos.mpr (pos s hs)))).mpr ?_)
    have m := Real.sqrt_le_sqrt (add_le_add
      ((sq_le_sq₀ hd (hd.trans he.le)).mpr he.le) (le_refl (y s)))
    exact ((current_upper δ (h.speed s hs) (nonnegative h hs)).trans
      (mul_le_mul_of_nonneg_left m (mul_nonneg zero_le_two (h.speed s hs)))).trans_eq (by ring)
  have dec : AntitoneOn f (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (df s hs).continuousAt.continuousWithinAt)
      (fun s hs => (df s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => neg s (interior_subset hs))
  have s := dec left_mem_Ici ht ht
  simp only [f,h.zero,h.start,add_zero,sub_zero,Real.sqrt_sq (hd.trans he.le)] at s
  have e₂ := (Real.sqrt_le_iff.mp (sub_le_iff_le_add.mp s)).2
  linarith only [e₂]

theorem upper (h : Branch δ a v y) (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    y t ≤ (a t)^2+2*δ*a t := by
  have hi : Ioi δ ⊆ {e | y t ≤ (a t)^2+2*e*a t} := fun _ he => upper_aux h hd he ht
  have hc : Continuous (fun e : ℝ => (a t)^2+2*e*a t) :=
    continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
  have hm : δ ∈ closure (Ioi δ) := by rw [closure_Ioi]; exact le_refl δ
  exact closure_minimal hi (isClosed_le continuous_const hc) hm

theorem clipped (h : Branch δ a v y) (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (ht : 0 ≤ t) :
    y t ≤ 3/16 := by
  obtain ⟨hn,hb⟩ := h.box t ht
  exact (upper h hd ht).trans (by nlinarith only [hn,hb,mul_le_mul_of_nonneg_right hu hn])

theorem active_rate (h : Branch δ a v y) (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (ht : 0 ≤ t) :
    HasDerivAt y (2*v t*Real.sqrt (δ^2+y t)) t := by
  have e := h.dy t ht
  rwa [current_eq _ _ (nonnegative h ht) (clipped h hd hu ht)] at e

end Kasumi.Ignition

namespace Kasumi.Ignition
open Set
variable {a v y : ℝ → ℝ} {δ t s : ℝ}

theorem root_progress (h : Branch δ a v y) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    (hs : 0 ≤ s) (ht : s ≤ t) (hp : ∀ u ∈ Ioo s t, 0 < δ^2+y u) :
    Real.sqrt (δ^2+y t) - a t = Real.sqrt (δ^2+y s) - a s := by
  let f := fun z => Real.sqrt (δ^2+y z) - a z
  have hc : ContinuousOn f (Icc s t) := by
    intro z hz
    have h0 := hs.trans hz.1
    have hy : ContinuousAt (fun u => δ^2 + y u) z :=
      continuousAt_const.add (h.dy z h0).continuousAt
    exact (hy.sqrt.sub (h.da z h0).continuousAt).continuousWithinAt
  have d (z) (hz : z ∈ interior (Icc s t)) :
      HasDerivWithinAt f 0 (interior (Icc s t)) z := by
    rw [interior_Icc] at hz
    have h0 := hs.trans hz.1.le
    have pos := hp z hz
    have g := (((active_rate h hd hu h0).const_add (δ^2)).sqrt pos.ne').sub (h.da z h0)
    have nz := (Real.sqrt_pos.mpr pos).ne'
    refine g.hasDerivWithinAt.congr_deriv ?_
    field_simp
    ring
  have u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc d (fun _ _ => le_rfl)
  have z := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc d (fun _ _ => le_rfl)
  exact (z (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht).antisymm
    (u (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)

theorem positive_branch (h : Branch δ a v y) (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ t) : y t = (a t)^2 + 2*δ*a t := by
  have p := root_progress h hd.le hu le_rfl ht (fun z hz =>
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (nonnegative h hz.1.le))
  rw [h.zero,h.start,add_zero,sub_zero,Real.sqrt_sq hd.le] at p
  have q := Real.sq_sqrt (add_nonneg (sq_nonneg δ) (nonnegative h ht))
  rw [sub_eq_iff_eq_add.mp p] at q
  linarith only [q]

theorem threshold (h : Branch 0 a v y) {T : ℝ} (ht : 0 ≤ T) (hp : 0 < y T) :
    ∃ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, y s = 0) ∧ (∀ s > r, 0 < y s) := by
  have hc : ContinuousOn y (Icc 0 T) := fun u hu => (h.dy u hu.1).continuousAt.continuousWithinAt
  have cp := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0:ℝ)))) inter_subset_left
  obtain ⟨r,⟨hr,z⟩,last⟩ := cp.exists_isGreatest ⟨0,left_mem_Icc.mpr ht,h.start⟩
  change y r = 0 at z
  refine ⟨r,hr,fun u hu => ((increasing h hu.1 hr.1 hu.2).trans_eq z).antisymm
    (nonnegative h hu.1),fun u hu => ?_⟩
  have h0 := hr.1.trans hu.le
  rcases le_total u T with hlo|hhi
  · exact lt_of_le_of_ne (nonnegative h h0) fun e => (not_le.mpr hu) (last ⟨⟨h0,hlo⟩,e.symm⟩)
  exact hp.trans_le (increasing h ht h0 hhi)

/-- All histories on the whole forward half-line, including permanent rest. -/
theorem classify (h : Branch 0 a v y) :
    ∃ θ ∈ Icc (0:ℝ) (1/4), ∀ t ≥ 0, y t = Evolve.start (a t-θ) := by
  by_cases e : ∃ T ≥ 0, 0 < y T
  · obtain ⟨T,ht,hp⟩ := e
    obtain ⟨r,hr,pre,post⟩ := threshold h ht hp
    refine ⟨a r,h.box r hr.1,fun t ht => ?_⟩
    rcases le_or_gt t r with ht'|ht'
    · have hle := clock_mono h ht hr.1 ht'
      rw [pre t ⟨ht,ht'⟩,Evolve.start,max_eq_right (sub_nonpos.mpr hle)]
      norm_num
    have z : y r = 0 := pre r ⟨hr.1,le_rfl⟩
    have w := root_progress h le_rfl (by norm_num) hr.1 ht'.le
      (fun u hu => add_pos_of_nonneg_of_pos (sq_nonneg _) (post u hu.1))
    rw [z,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,Real.sqrt_zero] at w
    have eq : a t - a r = Real.sqrt (y t) := by linarith only [w]
    rw [Evolve.start,eq,max_eq_left (Real.sqrt_nonneg _),Real.sq_sqrt (nonnegative h ht)]
  refine ⟨1/4,⟨by norm_num,le_rfl⟩,fun t ht => ?_⟩
  have hy := le_of_not_gt fun g => e ⟨t,ht,g⟩
  rw [hy.antisymm (nonnegative h ht),Evolve.start,max_eq_right (sub_nonpos.mpr (h.box t ht).2)]
  norm_num

end Kasumi.Ignition

namespace Kasumi.Ignition
open Set Coupled General

variable {b U Q δ t : ℝ} {w : Scalar} {x : X}

theorem scalar (b U Q δ : ℝ) (w : Scalar) (x : X) :
    source b U Q δ w x = current δ (Trigger.speed b U Q x) (w x) := by
  unfold source Trigger.law current
  rw [show (base b x+w x-(base b x+(1-w x))+1)/2 = w x by ring,
    show base b x+(1-w x)-(base b x+w x) = 1-2*w x by ring]

theorem branch (h : History b U Q δ w) (x : X) :
    Branch δ (fun s => Trigger.amp b U Q (line b U x s))
      (fun s => Trigger.speed b U Q (line b U x s)) (fun s => w (line b U x s)) where
  zero := Trigger.amp_trace b U Q (.inl (clock _ _ _ _))
  start := h.initial _ (clock _ _ _ _)
  box s _ := Trigger.amp_bounds _ _ _ _
  speed s hs := Trigger.speed_nonneg _ _ _ (by rw [clock]; exact hs)
  da s _ := clock_rate b U Q _ _
  dy s _ := by
    have d := along_line b U h.smooth x s
    rwa [h.balance,scalar] at d

theorem dominant (h : History b U Q δ w) (hd : 0 ≤ δ) (ht : 0 ≤ x 0) :
    0 ≤ w x ∧ w x ≤ Trigger.path b U Q δ x := by
  have e := branch h x
  simpa only [here,Trigger.path] using And.intro (nonnegative e ht) (upper e hd ht)

theorem power_bound (h : History b U Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ x 0) :
    0 ≤ source b U Q δ w x ∧ source b U Q δ w x ≤ Trigger.power b U Q δ x := by
  obtain ⟨a,c⟩ := dominant h hd ht
  have z := Trigger.speed_nonneg b U Q ht
  rw [scalar]
  refine ⟨current_nonnegative δ _ z, ?_⟩
  have e := active_source b U Q hd hu
  rw [← congrFun e x, scalar, current_eq _ _ (Trigger.path_nonneg b U Q hd x)
    (Trigger.path_le b U Q hu x)]
  exact (current_upper _ z a).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add le_rfl c)) (mul_nonneg zero_le_two z))

theorem determined (h : History b U Q δ w) (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ x 0) : w x = Trigger.path b U Q δ x := by
  simpa only [here,Trigger.path] using positive_branch (branch h x) hd hu ht

theorem time_line (h : History b U Q 0 w) (x : X) :
    ∃ θ ∈ Icc (0:ℝ) (1/4), ∀ t ≥ 0,
      w (line b U x t) = Evolve.start (Trigger.amp b U Q (line b U x t) - θ) :=
  classify (branch h x)

def wait (b U Q : ℝ) (θ : Vec → ℝ) (x : X) :=
  Evolve.start (Trigger.amp b U Q x - θ (Trigger.label b U Q x))

theorem wait_zero {θ : Vec → ℝ} (hn : ∀ y, 0 ≤ θ y)
    (hx : x 0 = 0 ∨ Trigger.wall b U Q x) : wait b U Q θ x = 0 := by
  unfold wait Evolve.start
  rw [Trigger.amp_trace _ _ _ hx,max_eq_right (sub_nonpos.mpr (hn _))]
  norm_num

theorem wait_c1 (b U Q : ℝ) {θ : Vec → ℝ} (h : ContDiff ℝ 1 θ) :
    ContDiff ℝ 1 (wait b U Q θ) :=
  Evolve.start_smooth.comp ((Trigger.amp_c1 _ _ _).sub (h.comp (Trigger.label_c1 _ _ _)))

theorem waiting (b U Q : ℝ) {θ : Vec → ℝ} (h : ContDiff ℝ 1 θ) (hn : ∀ y, 0 ≤ θ y) :
    History b U Q 0 (wait b U Q θ) := by
  have hw := wait_c1 b U Q h
  refine ⟨hw,fun _ i => wait_zero hn (.inl i),fun _ i => wait_zero hn (.inr i),fun x => ?_⟩
  let z := Trigger.amp b U Q x - θ (Trigger.label b U Q x)
  have ht := (clock_rate b U Q x (x 0)).sub_const (θ (Trigger.label b U Q x))
  have hd := (Evolve.start_rate _).comp (x 0) ht
  have hc := along_line b U hw x (x 0)
  simp only [wait,keep,here] at hc hd
  rw [scalar,hc.unique hd]
  have hb := Trigger.amp_bounds b U Q x
  have hz : max z 0 ≤ 1/4 := max_le (by unfold z; linarith only [hb.2, hn (Trigger.label b U Q x)])
    (by norm_num)
  have h₀ : 0 ≤ max z 0 := le_max_right _ _
  have he : wait b U Q θ x = (max z 0)^2 := rfl
  rw [he,current_eq _ _ (sq_nonneg _) (by nlinarith only [hz,h₀]),
    zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq h₀]
  unfold z
  ring

theorem attainable (b U Q : ℝ) (x : X) {m : ℝ} (ht : 0 ≤ x 0) :
    (∃ w, History b U Q 0 w ∧ w x = m) ↔ m ∈ Icc 0 ((Trigger.amp b U Q x)^2) := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa [Trigger.path,mem_Icc] using dominant hu le_rfl ht
  rintro ⟨hm,hu⟩
  have hθ : 0 ≤ Trigger.amp b U Q x - Real.sqrt m :=
    sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨(Trigger.amp_bounds _ _ _ _).1,hu⟩)
  refine ⟨_,waiting b U Q (θ := fun _ => Trigger.amp b U Q x - Real.sqrt m)
    contDiff_const (fun _ => hθ),?_⟩
  simp [wait,Evolve.start,max_eq_left (Real.sqrt_nonneg m),Real.sq_sqrt hm]

end Kasumi.Ignition

namespace Kasumi.Ignition
open Coupled General Set MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [DecidableEq I]
  {p : Flow C E I} {l h : I} {b U Q δ : ℝ} {w v : Scalar}

def trial (p : Flow C E I) (l h : I) (b U Q δ : ℝ) (w : Scalar) :=
  Carrier.shift p l h w (source b U Q δ w)

/-- The right hand side is evaluated at the local pair of unknown energies. -/
theorem coupled (d : Carrier.Pair p l h b U) (Q δ : ℝ) (w : Scalar) (c : C) (x : X) :
    let z := trial p l h b U Q δ w
    let j := Trigger.law b U Q δ x ((z.field c l).e x) ((z.field c h).e x)
    z.input c x l = p.input c x l + j ∧ z.input c x h = p.input c x h - j ∧
      ∀ i, i ≠ l → i ≠ h → z.input c x i = p.input c x i := by
  dsimp only [trial]
  rw [(Carrier.cold d _ _ c x).1,(Carrier.hot d _ _ c x).1]
  exact ⟨(Carrier.cold d _ _ c x).2.1,(Carrier.hot d _ _ c x).2.1,
    fun _ hi hj => (Carrier.unchanged _ _ _ _ hi hj).2.2 x⟩

theorem physical (d : Carrier.Pair p l h b U) (a : History b U Q δ w)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (c : C) {x : X} (ht : 0 ≤ x 0) :
    let z := trial p l h b U Q δ w
    0 < (z.field c l).e x ∧
    (z.field c l).e x < (z.field c h).e x ∧
    0 ≤ z.input c x l - p.input c x l ∧
    0 ≤ Carrier.rate b U (z.entropy c l) x + Carrier.rate b U (z.entropy c h) x := by
  have hw := dominant a hd ht
  have hb := hw.2.trans (Trigger.path_le _ _ _ hu x)
  have h₀ : 0 < 1+b^2*x 0+w x := add_pos_of_pos_of_nonneg (base_pos ht) hw.1
  have h₁ : 1+b^2*x 0+w x < 1+b^2*x 0+(1-w x) := by linarith only [hb]
  have h₂ := (power_bound a hd hu ht).1
  dsimp only [trial]
  rw [(Carrier.cold d _ _ c x).1,(Carrier.hot d _ _ c x).1,
    (Carrier.cold d _ _ c x).2.1,add_sub_cancel_left]
  exact ⟨h₀,h₁,h₂,Carrier.entropy_production d a.smooth (a.balance x) c h₀ (h₀.trans h₁)
    (mul_nonneg h₂ (by linarith only [hb]))⟩

variable [Fintype C] [Fintype I]

/-- No smoothness of the unknown history is imposed separately. -/
structure Fitted (p : Flow C E I) (l h : I) (b U Q δ : ℝ) (w : Scalar) : Prop where
  solution : Solution (trial p l h b U Q δ w)
  initial : ∀ x : X, x 0 = 0 → w x = 0
  wall : ∀ x, Trigger.wall b U Q x → w x = 0

theorem fit (d : Carrier.Pair p l h b U) (hp : Solution p) (a : History b U Q δ w) :
    Fitted p l h b U Q δ w :=
  ⟨(Carrier.solution_iff d hp a.smooth _).mpr
    (fun _ => Filter.Eventually.of_forall a.balance),a.initial,a.wall⟩

theorem fitted_iff [Nonempty C] (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) : Fitted p l h b U Q δ w ↔ History b U Q δ w := by
  refine ⟨fun f => ?_,fit d hp⟩
  have hw := Carrier.recover_c1 d f.solution
  have e := (Carrier.exact_regular_iff d hp (source_continuous hw b U Q δ) hz).mp f.solution
  exact ⟨hw,f.initial,f.wall,e.2⟩

theorem identical_data {δ' : ℝ} (fw : Fitted p l h b U Q δ w) (fv : Fitted p l h b U Q δ' v)
    {x : X} (hx : x 0 = 0 ∨ Trigger.wall b U Q x) (c : C) (i : I) :
    let a := trial p l h b U Q δ w
    let z := trial p l h b U Q δ' v
    traceAt (a.field c i) x (a.entropy c i x) = traceAt (z.field c i) x (z.entropy c i x) ∧
    (a.field c i).F x = (z.field c i).F x ∧ (a.field c i).pressure x = (z.field c i).pressure x ∧
    (a.field c i).τ x = (z.field c i).τ x ∧ a.input c x = z.input c x ∧ a.transfer c x = z.transfer c x := by
  have e : w x = v x := hx.elim (fun k => (fw.initial x k).trans (fv.initial x k).symm)
    (fun k => (fw.wall x k).trans (fv.wall x k).symm)
  have t : source b U Q δ w x = source b U Q δ' v x := by
    unfold source
    rw [Trigger.law_trace _ _ _ _ hx,Trigger.law_trace _ _ _ _ hx]
  exact Carrier.coincide p _ _ e t c i

theorem observed (d : Carrier.Pair p l h b U) {φ : Scalar} (a : Admissible p φ)
    (Q δ δ' : ℝ) (w v : Scalar) :
    let z := trial p l h b U Q δ w
    let y := trial p l h b U Q δ' v
    WeakSystem z φ ∧ z.snapshot = y.snapshot ∧
    z.compression = p.compression ∧ z.drag = p.drag ∧ z.visc = p.visc ∧
    z.press = p.press ∧ z.shock = p.shock ∧ z.slip = p.slip ∧
    ∀ r, z.eight φ r = p.eight φ r := by
  obtain ⟨c,j,t⟩ := Carrier.volume_heat p l h w (source b U Q δ w)
  obtain ⟨e,s,k⟩ := Carrier.sheets d w (source b U Q δ w)
  exact ⟨Carrier.weak_blind d a _ _,Carrier.snapshot d _ _ _ _,c,j,t,e,s,k,
    Carrier.eight d a.localLaws a.test _ _⟩

end Kasumi.Ignition

namespace Kasumi.Ignition
open Coupled General MeasureTheory Set

variable {C E I : Type*} [MeasurableSpace E] [DecidableEq I] [Fintype C] [Fintype I]
  {p : Flow C E I} {l h : I} {b U Q δ R : ℝ} {w : Scalar}

theorem defect_iff (d : Carrier.Pair p l h b U) (hp : Solution p) (hz : p.geo.zone = univ)
    (hw : ContDiff ℝ 1 w) (Q δ R : ℝ) :
    Carrier.Within (trial p l h b U Q δ w) R ↔
      ∀ x, |Carrier.rate b U w x - source b U Q δ w x| ≤ R :=
  Carrier.within_univ_iff d hp hw (source_continuous hw b U Q δ) hz

theorem rest_error (d : Carrier.Pair p l h b U) (hp : Solution p) (hz : p.geo.zone = univ)
    (hd : 0 ≤ δ) (Q R : ℝ) :
    Carrier.Within (trial p l h b U Q δ 0) R ↔ 3 * Real.sqrt 3 / 16 * δ ≤ R := by
  rw [defect_iff d hp hz (w := 0) contDiff_const,← Trigger.stopped_max b U Q hd,at_rest b U Q hd]
  have e (x : X) : Carrier.rate b U 0 x = 0 := by simp [Carrier.rate,dx,Pi.zero_def]
  simp only [e, zero_sub,abs_neg,Trigger.law_stopped b U Q hd,forall_const]

theorem false_solution (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) (hd : 0 < δ) (Q : ℝ) :
    ¬ Solution (trial p l h b U Q δ 0) := by
  intro hs
  have hw : ContDiff ℝ 1 (0 : Scalar) := contDiff_const
  have e := (Carrier.solution_univ_iff d hp hw (source_continuous hw b U Q δ) hz).mp hs
  have g : Carrier.Within (trial p l h b U Q δ 0) 0 :=
    (defect_iff d hp hz hw Q δ 0).mpr (by intro x; rw [e]; simp)
  exact (not_le.mpr (by positivity)) ((rest_error d hp hz hd.le Q 0).mp g)

omit [Fintype C] [Fintype I] in
theorem exact_gap (d : Carrier.Pair p l h b U) (hd : 0 ≤ δ) (Q : ℝ) (c : C) (R : ℝ) :
    let z := trial p l h b U Q δ (Trigger.path b U Q δ)
    let y := trial p l h b U Q δ 0
    (∀ᵐ x ∂volume.restrict (Trigger.tube b U Q),
      |(z.field c l).e x - (y.field c l).e x| ≤ R) ↔ 1/64+δ/4 ≤ R := by
  dsimp only [trial]
  simp only [(Carrier.cold d _ _ _ _).1,Pi.zero_apply,add_zero,add_sub_cancel_left,
    abs_of_nonneg (Trigger.path_nonneg b U Q hd _)]
  exact Trigger.path_max_ae b U Q hd R

/-- The gap survives restriction to actual cells, even if the largest
point value occurs on a front ignored by all bulk equations. -/
theorem cell_gap (d : Carrier.Pair p l h b U) (hp : Solution p) (hz : p.geo.zone = univ)
    (hd : 0 ≤ δ) (Q : ℝ) (hr : R < 1/64+δ/4) :
    let z := trial p l h b U Q δ (Trigger.path b U Q δ)
    let y := trial p l h b U Q δ 0
    ∃ c, 0 < volume {x ∈ Trigger.tube b U Q | x ∈ p.geo.cell c ∧
      R < |(z.field c l).e x - (y.field c l).e x|} := by
  dsimp only
  by_contra! hn
  have hc := hp.cover
  rw [hz,Measure.restrict_univ] at hc
  have hcov := ae_restrict_of_ae (s := Trigger.tube b U Q) hc
  have ha : ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q), ∀ c,
      x ∈ p.geo.cell c →
      |((trial p l h b U Q δ (Trigger.path b U Q δ)).field c l).e x -
        ((trial p l h b U Q δ 0).field c l).e x| ≤ R := by
    refine ae_all_iff.mpr fun c => ?_
    rw [ae_restrict_iff' (Trigger.tube_closed b U Q).measurableSet,ae_iff]
    apply le_zero_iff.mp
    exact (measure_mono (fun x hx => by
      simp only [Set.mem_setOf_eq,not_forall,exists_prop,not_le] at hx
      exact hx)).trans (hn c)
  apply (not_le.mpr hr)
  apply (Trigger.path_max_ae b U Q hd R).mp
  filter_upwards [ha,hcov] with x t k
  obtain ⟨c,hc⟩ := k.exists
  have ht := t c hc
  simpa only [trial,(Carrier.cold d _ _ _ _).1,Pi.zero_apply,add_zero,add_sub_cancel_left,
    abs_of_nonneg (Trigger.path_nonneg b U Q hd _)] using ht

theorem no_uniform_accuracy (d : Carrier.Pair p l h b U) {φ : Scalar} (hp : Admissible p φ)
    (hz : p.geo.zone = univ) (Q : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) (1/4),
      let z := trial p l h b U Q δ (Trigger.path b U Q δ)
      let y := trial p l h b U Q δ 0
      Fitted p l h b U Q δ (Trigger.path b U Q δ) ∧
      WeakSystem y φ ∧ y.snapshot = z.snapshot ∧ (∀ r, y.eight φ r = z.eight φ r) ∧
      Carrier.Within y ε ∧ ¬Solution y ∧
      ∃ c, 0 < volume {x ∈ Trigger.tube b U Q | x ∈ p.geo.cell c ∧
        1/64 < |(z.field c l).e x - (y.field c l).e x|} := by
  let δ := min ε (1/4)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hu : δ ≤ 1/4 := min_le_right _ _
  have a := observed d hp Q δ δ 0 (Trigger.path b U Q δ)
  refine ⟨δ,⟨hd,hu⟩,fit d hp.localLaws (active b U Q hd.le hu),a.1,a.2.1,?_,
    (rest_error d hp.localLaws hz hd.le Q ε).mpr ?_,false_solution d hp.localLaws hz hd Q,
    cell_gap d hp.localLaws hz hd.le Q (by linarith)⟩
  · intro r
    unfold trial
    rw [Carrier.eight d hp.localLaws hp.test, Carrier.eight d hp.localLaws hp.test]
  have k : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact (mul_le_of_le_one_left hd.le (by linarith only [k] :
    3 * Real.sqrt 3 / 16 ≤ 1)).trans (min_le_left _ _)

end Kasumi.Ignition

end

#print axioms Kasumi.Ignition.base_pos
#print axioms Kasumi.Ignition.active_source
#print axioms Kasumi.Ignition.active
#print axioms Kasumi.Ignition.at_rest
#print axioms Kasumi.Ignition.stopped
#print axioms Kasumi.Ignition.source_continuous
#print axioms Kasumi.Ignition.here
#print axioms Kasumi.Ignition.clock
#print axioms Kasumi.Ignition.keep
#print axioms Kasumi.Ignition.along_line
#print axioms Kasumi.Ignition.clock_rate
#print axioms Kasumi.Ignition.current_nonnegative
#print axioms Kasumi.Ignition.current_upper
#print axioms Kasumi.Ignition.current_eq
#print axioms Kasumi.Ignition.clock_mono
#print axioms Kasumi.Ignition.increasing
#print axioms Kasumi.Ignition.nonnegative
#print axioms Kasumi.Ignition.upper_aux
#print axioms Kasumi.Ignition.upper
#print axioms Kasumi.Ignition.clipped
#print axioms Kasumi.Ignition.active_rate
#print axioms Kasumi.Ignition.root_progress
#print axioms Kasumi.Ignition.positive_branch
#print axioms Kasumi.Ignition.threshold
#print axioms Kasumi.Ignition.classify
#print axioms Kasumi.Ignition.scalar
#print axioms Kasumi.Ignition.branch
#print axioms Kasumi.Ignition.dominant
#print axioms Kasumi.Ignition.power_bound
#print axioms Kasumi.Ignition.determined
#print axioms Kasumi.Ignition.time_line
#print axioms Kasumi.Ignition.wait_zero
#print axioms Kasumi.Ignition.wait_c1
#print axioms Kasumi.Ignition.waiting
#print axioms Kasumi.Ignition.attainable
#print axioms Kasumi.Ignition.coupled
#print axioms Kasumi.Ignition.physical
#print axioms Kasumi.Ignition.fit
#print axioms Kasumi.Ignition.fitted_iff
#print axioms Kasumi.Ignition.identical_data
#print axioms Kasumi.Ignition.observed
#print axioms Kasumi.Ignition.defect_iff
#print axioms Kasumi.Ignition.rest_error
#print axioms Kasumi.Ignition.false_solution
#print axioms Kasumi.Ignition.exact_gap
#print axioms Kasumi.Ignition.cell_gap
#print axioms Kasumi.Ignition.no_uniform_accuracy
