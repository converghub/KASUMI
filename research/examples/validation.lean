import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import balance_rows
import Mathlib.MeasureTheory.Measure.OpenPos
import EvolveSolidParcel
import heat_rows
import moving_error
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import heat_error
import general_mask

/-! WP 47. Local a posteriori validation of the coupled equations, material motion, discontinuous fields and the eight heat and error terms. -/
noncomputable section

/-! A local test on a finite number of updates. The one-step map need
not be a contraction or preserve the small ball. A return test prevents
a periodic orbit from being mistaken for a root. -/
namespace Kasumi.Validation
open Set Metric Function Filter
open scoped NNReal Topology

section Tube

variable {B : Type*} [MetricSpace B] {T : B → B} {a x y : B} {n : ℕ} {q r s : ℝ}

def Gain (F : B → B) (a : B) (s q : ℝ) :=
  ∀ x ∈ closedBall a s, ∀ y ∈ closedBall a s, dist (F x) (F y) ≤ q * dist x y

def Return (T : B → B) (a : B) (n : ℕ) (r s : ℝ) :=
  n = 1 ∨ MapsTo T (closedBall a r) (closedBall a s) ∨
    (ContinuousOn T (closedBall a r) ∧ T a ∈ closedBall a s)

structure Block (T : B → B) (a : B) (n : ℕ) (r s q : ℝ) : Prop where
  steps : 0 < n
  radius : 0 ≤ r
  nested : r ≤ s
  positive : 0 ≤ q
  strict : q < 1
  gain : Gain (T^[n]) a s q
  defect : dist (T^[n] a) a ≤ (1-q)*r
  back : Return T a n r s

theorem invariant (h : Block T a n r s q) {u : ℝ} (hl : r ≤ u) (hu : u ≤ s) :
    MapsTo (T^[n]) (closedBall a u) (closedBall a u) := by
  intro b hb
  have hx : dist b a ≤ u := hb
  have e := h.gain b (mem_closedBall.mpr (hx.trans hu)) a
    (mem_closedBall_self (h.radius.trans h.nested))
  refine mem_closedBall.mpr ((dist_triangle _ (T^[n] a) _).trans ?_)
  have f := mul_le_mul_of_nonneg_left hx h.positive
  have g := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.strict.le)
  linarith only [h.defect,e,f,g]

theorem distance (h : Block T a n r s q) (hx : x ∈ closedBall a s)
    (hy : y ∈ closedBall a s) (hf : T^[n] y = y) :
    (1-q)*dist x y ≤ dist (T^[n] x) x := by
  have e := h.gain x hx y hy
  rw [hf] at e
  linarith only [e,dist_triangle_left x y (T^[n] x)]

theorem unique_iterate (h : Block T a n r s q) (hx : x ∈ closedBall a s)
    (hy : y ∈ closedBall a s) (fx : T^[n] x = x) (fy : T^[n] y = y) : x = y := by
  have e := distance h hx hy fy
  rw [fx,dist_self] at e
  by_contra hn
  exact (not_lt.mpr e) (mul_pos (sub_pos.mpr h.strict) (dist_pos.mpr hn))

theorem return_fixed (h : Block T a n r s q) (hx : x ∈ closedBall a r)
    (hf : T^[n] x = x) (ht : Tendsto (fun k : ℕ => (T^[n])^[k] a) atTop (𝓝 x)) :
    T x = x := by
  have hret : T x ∈ closedBall a s := by
    rcases h.back with he|hm|⟨hc,ha⟩
    · rw [he,iterate_one] at hf
      rw [hf]
      exact closedBall_subset_closedBall h.nested hx
    · exact hm hx
    have it : ∀ k : ℕ, (T^[n])^[k] a ∈ closedBall a r := fun k =>
      ((invariant h le_rfl h.nested).iterate k) (mem_closedBall_self h.radius)
    have tc := (hc x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ ht (Eventually.of_forall it))
    refine isClosed_closedBall.mem_of_tendsto tc (Eventually.of_forall fun k => ?_)
    change T ((T^[n])^[k] a) ∈ _
    rw [((Function.Commute.refl T).iterate_right n).iterate_right k a]
    exact ((invariant h h.nested le_rfl).iterate k) ha
  refine unique_iterate h hret (closedBall_subset_closedBall h.nested hx) ?_ hf
  rw [← ((Function.Commute.refl T).iterate_right n) x, hf]

theorem block_solution [CompleteSpace B] (h : Block T a n r s q) :
    ∃ x ∈ closedBall a r, T x = x ∧ (1-q)*dist x a ≤ dist (T^[n] a) a ∧
      (∀ y ∈ closedBall a s, T y = y → y = x) ∧
      Tendsto (fun k : ℕ => (T^[n])^[k] a) atTop (𝓝 x) := by
  have hm := invariant h le_rfl h.nested
  have hn : closedBall a r ⊆ closedBall a s := closedBall_subset_closedBall h.nested
  have hc : ContractingWith ⟨q,h.positive⟩ (hm.restrict _ _ _) :=
    ⟨NNReal.coe_lt_one.mp h.strict,lipschitzWith_iff_dist_le_mul.mpr
      (fun x y => h.gain _ (hn x.property) _ (hn y.property))⟩
  obtain ⟨b,hb,hf,ht,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc (mem_closedBall_self h.radius) (edist_ne_top _ _)
  refine ⟨b,hb,return_fixed h hb hf ht,?_,fun y hy e =>
    unique_iterate h hy (hn hb) (iterate_fixed e _) hf,ht⟩
  rw [dist_comm b]
  exact distance h (mem_closedBall_self (h.radius.trans h.nested)) (hn hb) hf

end Tube
end Kasumi.Validation

namespace Kasumi.Validation
open Set Function Filter Metric Finset
open scoped Topology

section Propagation
variable {I : Type*} [Fintype I] {B : I → Type*} [∀ i, MetricSpace (B i)]
  {a x y : ∀ i, B i} {T : (∀ i, B i) → ∀ i, B i} {n : ℕ} {r s q : ℝ}

def boxAt (a : ∀ i, B i) (d : I → ℝ) : Set (∀ i, B i) :=
  {x | ∀ i, dist (x i) (a i) ≤ d i}

/-- Each coordinate may be a field in a different complete space.
The approximate trajectory need not be an exact orbit. -/
structure Stages (T : (∀ i, B i) → ∀ i, B i) (a : ∀ i, B i) (n : ℕ) (s : ℝ)
    (z : ℕ → ∀ i, B i) (L : ℕ → I → I → ℝ) (w g e : ℕ → I → ℝ) : Prop where
  start : z 0 = a
  width : ∀ i, s ≤ w 0 i
  unit : ∀ i, 1 ≤ g 0 i
  initial : ∀ i, 0 ≤ e 0 i
  nonneg : ∀ k < n, ∀ i j, 0 ≤ L k i j
  variation : ∀ k < n, ∀ u ∈ boxAt (z k) (w k), ∀ v ∈ boxAt (z k) (w k), ∀ i,
    dist (T u i) (T v i) ≤ ∑ j, L k i j * dist (u j) (v j)
  guard : ∀ k < n, ∀ i, dist (T (z k) i) (z (k+1) i) +
    ∑ j, L k i j * w k j ≤ w (k+1) i
  sensitivity : ∀ k < n, ∀ i, ∑ j, L k i j * g k j ≤ g (k+1) i
  drift : ∀ k < n, ∀ i, dist (T (z k) i) (z (k+1) i) +
    ∑ j, L k i j * e k j ≤ e (k+1) i

variable {z : ℕ → ∀ i, B i} {L : ℕ → I → I → ℝ} {w g e : ℕ → I → ℝ}

theorem advance (h : Stages T a n s z L w g e) {k : ℕ} (hk : k < n)
    (hx : x ∈ boxAt (z k) (w k)) (hz : z k ∈ boxAt (z k) (w k))
    {d : I → ℝ} (hd : x ∈ boxAt (z k) d) (i : I) :
    dist (T x i) (z (k+1) i) ≤
      dist (T (z k) i) (z (k+1) i) + ∑ j, L k i j * d j := by
  rw [add_comm (dist _ _) (∑ j, L k i j * d j)]
  apply (dist_triangle _ (T (z k) i) _).trans
  exact add_le_add (h.variation k hk x hx _ hz i |>.trans
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd j) (h.nonneg k hk i j))) le_rfl

omit [Fintype I] in
theorem center_mem {b : ∀ i, B i} {d : I → ℝ} (hx : x ∈ boxAt b d) :
    b ∈ boxAt b d := by
  intro i
  rw [dist_self]
  exact dist_nonneg.trans (hx i)

theorem lift_stage (h : Stages T a n s z L w g e) (hx : x ∈ closedBall a s)
    (k : ℕ) (hk : k ≤ n) : T^[k] x ∈ boxAt (z k) (w k) := by
  induction k with
  | zero =>
    rw [h.start,iterate_zero_apply]
    exact fun i => (dist_le_pi_dist x a i).trans ((mem_closedBall.mp hx).trans (h.width i))
  | succ k ih =>
    rw [iterate_succ_apply']
    have hu := ih (Nat.le_of_succ_le hk)
    exact fun i => (advance h hk hu (center_mem hu) hu i).trans (h.guard k hk i)

theorem lift_drift (h : Stages T a n s z L w g e) (hs : 0 ≤ s)
    (k : ℕ) (hk : k ≤ n) : T^[k] a ∈ boxAt (z k) (e k) := by
  induction k with
  | zero =>
    rw [h.start,iterate_zero_apply]
    intro i
    rw [dist_self]
    exact h.initial i
  | succ k ih =>
    rw [iterate_succ_apply']
    have le := Nat.le_of_succ_le hk
    have hu := lift_stage h (mem_closedBall_self hs) k le
    exact fun i => (advance h hk hu (center_mem hu) (ih le) i).trans (h.drift k hk i)

theorem lift_gain (h : Stages T a n s z L w g e) (hx : x ∈ closedBall a s)
    (hy : y ∈ closedBall a s) (k : ℕ) (hk : k ≤ n) (i : I) :
    dist (T^[k] x i) (T^[k] y i) ≤ g k i * dist x y := by
  induction k generalizing i with
  | zero =>
    rw [iterate_zero_apply,iterate_zero_apply]
    exact (dist_le_pi_dist x y i).trans (le_mul_of_one_le_left dist_nonneg (h.unit i))
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have le := Nat.le_of_succ_le hk
    apply (h.variation k hk _ (lift_stage h hx k le) _ (lift_stage h hy k le) i).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.sensitivity k hk i) dist_nonneg)
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih le j) (h.nonneg k hk i j)

theorem stage_certificate (h : Stages T a n s z L w g e) (hn : 0 < n)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hg : ∀ i, g n i ≤ q)
    (he : ∀ i, e n i + dist (z n i) (a i) ≤ (1-q)*r)
    (hb : Return T a n r s) : Block T a n r s q where
  steps := hn
  radius := hr
  nested := hrs
  positive := hq
  strict := hq₁
  gain := fun _ hx _ hy => (dist_pi_le_iff (mul_nonneg hq dist_nonneg)).mpr
    fun i => (lift_gain h hx hy n le_rfl i).trans (mul_le_mul_of_nonneg_right (hg i) dist_nonneg)
  defect := by
    have b := lift_drift h (hr.trans hrs) n le_rfl
    apply (dist_pi_le_iff (mul_nonneg (sub_nonneg.mpr hq₁.le) hr)).mpr
    exact fun i => (dist_triangle _ (z n i) _).trans
      ((add_le_add (b i) le_rfl).trans (he i))
  back := hb

/-- The uniform radius is only a fallback. Each output retains its
own propagated gain and rounding or modelling allowance. -/
theorem individual (h : Stages T a n s z L w g e) (hx : x ∈ closedBall a s)
    (hf : T x = x) (i : I) :
    dist (x i) (a i) ≤ g n i * dist x a + e n i + dist (z n i) (a i) := by
  have hs := dist_nonneg.trans (mem_closedBall.mp hx)
  have b := lift_gain h hx (mem_closedBall_self hs) n le_rfl i
  rw [iterate_fixed hf] at b
  exact (dist_triangle _ (z n i) _).trans (add_le_add
    ((dist_triangle _ (T^[n] a i) _).trans (add_le_add b (lift_drift h hs n le_rfl i))) le_rfl)

end Propagation
end Kasumi.Validation

namespace Kasumi.Validation
open Set Metric Function Filter
open scoped Topology

section Linear
variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {a : B} {q r s : ℝ} {F : B → D} {A : D →L[ℝ] B}

def correction (A : D →L[ℝ] B) (F : B → D) (x : B) := x - A (F x)

theorem correction_dist (A : D →L[ℝ] B) (F : B → D) (x : B) :
    dist (correction A F x) x = ‖A (F x)‖ := by
  rw [dist_eq_norm_sub,correction,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem correction_fix {x : B} (hi : ∀ z, A (F z) = 0 → F z = 0) :
    correction A F x = x ↔ F x = 0 := by
  rw [correction,sub_eq_self]
  exact ⟨hi x,fun h => by rw [h,map_zero]⟩

theorem differential_gain {T : B → B} {D₁ : B → B →L[ℝ] B}
    (hd : ∀ x ∈ closedBall a s, HasFDerivWithinAt T (D₁ x) (closedBall a s) x)
    (hz : ∀ x ∈ closedBall a s, ‖D₁ x‖ ≤ q) : Gain T a s q := by
  intro x hx y hy
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hz hy hx

/-- The preconditioner can lose control of directions outside the
range of the residual. Its restricted kernel is checked separately. -/
theorem newton_block {D₁ : B → B →L[ℝ] D} {α β : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hq : 0 ≤ q) (hl : q < 1)
    (hF : ∀ x ∈ closedBall a s, HasFDerivWithinAt F (D₁ x) (closedBall a s) x)
    (hc : ‖ContinuousLinearMap.id ℝ B - A.comp (D₁ a)‖ ≤ α)
    (hd : ∀ x ∈ closedBall a s, ‖D₁ a - D₁ x‖ ≤ β)
    (hs : α + ‖A‖*β ≤ q)
    (he : ‖A (F a)‖ ≤ (1-q)*r) :
    Block (correction A F) a 1 r s q := by
  refine ⟨Nat.one_pos,hr,hrs,hq,hl,?_,?_,Or.inl rfl⟩
  · rw [iterate_one]
    apply differential_gain (D₁ := fun x => ContinuousLinearMap.id ℝ B - A.comp (D₁ x))
    · exact fun x hx => (hasFDerivWithinAt_id x _).sub
        (A.hasFDerivAt.comp_hasFDerivWithinAt x (hF x hx))
    intro x hx
    have eq : ContinuousLinearMap.id ℝ B - A.comp (D₁ x) =
        (ContinuousLinearMap.id ℝ B - A.comp (D₁ a)) + A.comp (D₁ a - D₁ x) := by
      rw [ContinuousLinearMap.comp_sub,sub_add_sub_cancel]
    rw [eq]
    exact (norm_add_le _ _).trans ((add_le_add hc
      ((A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hd _ hx) (norm_nonneg _)))).trans hs)
  · rwa [iterate_one,correction_dist]

theorem newton_root [CompleteSpace B] (h : Block (correction A F) a 1 r s q)
    (hA : ∀ x ∈ closedBall a r, A (F x) = 0 → F x = 0) :
    ∃ x ∈ closedBall a r, F x = 0 ∧ (1-q)*dist x a ≤ ‖A (F a)‖ ∧
      (∀ y ∈ closedBall a s, F y = 0 → y = x) ∧
      (∀ y ∈ closedBall a s, (1-q)*dist y x ≤ ‖A (F y)‖) := by
  obtain ⟨x,hx,hf,hd,hu,_⟩ := block_solution h
  rw [iterate_one,correction_dist] at hd
  refine ⟨x,hx,hA x hx (sub_eq_self.mp hf),hd,fun y hy hfy =>
    hu y hy (by simp [correction,hfy]),fun y hy => ?_⟩
  have c := distance h hy (closedBall_subset_closedBall h.nested hx) (iterate_fixed hf 1)
  rwa [iterate_one,correction_dist] at c

end Linear
end Kasumi.Validation

namespace Kasumi.Validation
open Set Metric Function Filter
open scoped Topology

section CoupledStep

variable {B D : Type*} [MetricSpace B] [MetricSpace D]
    {a : B × D} {g : D → B} {f : B → D} {L K r s : ℝ}

def alternate (g : D → B) (f : B → D) (x : B × D) := (g x.2, f x.1)

theorem two_gain (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hg : ∀ x y, dist (g x) (g y) ≤ L * dist x y)
    (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    Gain ((alternate g f)^[2]) a s (L*K) := by
  intro x _ y _
  rw [show (alternate g f)^[2] x = (g (f x.1), f (g x.2)) from rfl,
    show (alternate g f)^[2] y = (g (f y.1), f (g y.2)) from rfl,Prod.dist_eq,Prod.dist_eq]
  apply max_le
  · rw [mul_assoc]
    exact (hg _ _).trans (mul_le_mul_of_nonneg_left
      ((hf _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)) hL)
  · rw [mul_comm L K,mul_assoc]
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left
      ((hg _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)) hK)

theorem alternate_block (hL : 0 ≤ L) (hK : 0 ≤ K) (hl : L*K < 1)
    (hg : ∀ x y, dist (g x) (g y) ≤ L * dist x y)
    (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y)
    (hr : 0 ≤ r) (hs : r ≤ s)
    (h₀ : dist (alternate g f a) a ≤ s)
    (h₁ : dist (g (f a.1)) a.1 ≤ (1-L*K)*r)
    (h₂ : dist (f (g a.2)) a.2 ≤ (1-L*K)*r) :
    Block (alternate g f) a 2 r s (L*K) := by
  refine ⟨by decide,hr,hs,mul_nonneg hL hK,hl,two_gain hL hK hg hf,?_,
    Or.inr (Or.inr ⟨?_,h₀⟩)⟩
  · exact max_le h₁ h₂
  have cg : LipschitzWith ⟨L,hL⟩ g := lipschitzWith_iff_dist_le_mul.mpr hg
  have cf : LipschitzWith ⟨K,hK⟩ f := lipschitzWith_iff_dist_le_mul.mpr hf
  exact ((cg.continuous.comp continuous_snd).prodMk (cf.continuous.comp continuous_fst)).continuousOn

/-- The forward subsystem is allowed to amplify errors. -/
theorem return_example :
    let T := alternate (fun x : ℝ => 2*x+1) (fun x : ℝ => x/8)
    Block T (0,0) 2 (4/3) 2 (1/4) ∧
    dist ((0,0) : ℝ × ℝ) (0,1) < dist (T (0,0)) (T (0,1)) ∧
    T (4/3,1/6) = (4/3,1/6) ∧ dist (T (0,4/3)) (0,0) > 2 := by
  intro T
  refine ⟨?_,?_,?_,?_⟩
  · rw [show (1:ℝ)/4 = 2*(1/8) by norm_num]
    refine alternate_block (by norm_num) (by norm_num) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro x y
      rw [Real.dist_eq,Real.dist_eq,show 2*x+1-(2*y+1)=2*(x-y) by ring,abs_mul,abs_of_pos zero_lt_two]
    · intro x y
      rw [Real.dist_eq,Real.dist_eq,show x/8-y/8=(1/8)*(x-y) by ring,abs_mul,
        abs_of_pos (show (0:ℝ)<1/8 by norm_num)]
    all_goals norm_num [alternate,Prod.dist_eq,Real.dist_eq,max_def]
  all_goals norm_num [T,alternate,Prod.dist_eq,Real.dist_eq,max_def]

/-- A block that is constant and has zero drift on a closed ball can
still belong to an iteration with no fixed point anywhere. -/
def cycle (x : ℝ) : ℝ := if |x| ≤ 1/2 then 1 else 0

theorem no_return :
    Gain (cycle^[2]) 0 (1/2) 0 ∧ dist (cycle^[2] 0) 0 = 0 ∧
      (∀ x, cycle x ≠ x) ∧ ¬ Return cycle 0 2 (1/2) (1/2) := by
  have a : (0:ℝ) ∈ closedBall 0 (1/2) := mem_closedBall_self (by norm_num)
  have b : cycle 0 ∉ closedBall 0 (1/2) := by
    norm_num [cycle,mem_closedBall,Real.dist_eq]
  have z (x : ℝ) (hx : x ∈ closedBall 0 (1/2)) : cycle^[2] x = 0 := by
    have e : |x| ≤ 1/2 := by simpa [mem_closedBall,Real.dist_eq] using hx
    change cycle (cycle x) = _
    rw [show cycle x = 1 from if_pos e]
    norm_num [cycle]
  refine ⟨fun x hx y hy => by rw [z x hx,z y hy,dist_self,zero_mul],by rw [z 0 a,dist_self],?_,?_⟩
  · intro x h
    unfold cycle at h
    split_ifs at h <;> subst x <;> norm_num at *
  · rintro (u|h|h)
    · contradiction
    · exact b (h a)
    · exact b h.2

end CoupledStep
end Kasumi.Validation

namespace Kasumi.Validation
open General Coupled MeasureTheory Filter Set
open scoped Topology

section Transfer

/-- A site can only be used for a converse if the almost-everywhere
equation determines its evaluation. This can fail at an isolated point. -/
def Detect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (u : Ω → ℝ) :=
  (∀ᵐ z ∂μ, u z = 0) → ∀ z ∈ A, u z = 0

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {A : Set Ω} {u : Ω → ℝ}

theorem detect_support (h : ContinuousOn u A)
    (hs : ∀ z ∈ A, (𝓝[A] z ⊓ ae μ).NeBot) : Detect μ A u := by
  intro he z hz
  letI := hs z hz
  have eq : u =ᶠ[𝓝[A] z ⊓ ae μ] fun _ => 0 := Filter.Eventually.filter_mono inf_le_right he
  exact tendsto_nhds_unique ((h z hz).tendsto.mono_left inf_le_left)
    (tendsto_const_nhds.congr' eq.symm)

theorem detect_cell [μ.IsOpenPosMeasure] (h : ContinuousOn u A)
    (hd : A ⊆ closure (interior A)) : Detect (μ.restrict A) A u :=
  fun he => Measure.eqOn_of_ae_eq (f := u) (g := fun _ => 0) he h continuousOn_const hd

theorem detect_atom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hs : ∀ z ∈ A, μ {z} ≠ 0) (u : Ω → ℝ) : Detect μ A u := by
  intro he z hz
  by_contra hn
  exact hs z hz (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp he))

end Transfer

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] {p : Flow C E I} {s : Sites C E}

structure Visible (p : Flow C E I) (s : Sites C E) : Prop where
  bulk : ∀ c r, Detect (volume.restrict (p.geo.cell c)) (s.bulk c)
    (fun x => bulkValue p c x r)
  sheet : ∀ i r, Detect p.geo.surface s.sheet (fun z => faceValue (p.face z i) r)

variable [Fintype C]

theorem captured (h : Solution p) (v : Visible p s) : rows p s = 0 := by
  apply (rows_iff _ _).mpr
  refine ⟨fun c x hx r => v.bulk c r ?_ x hx, fun z hz i r => v.sheet i r ?_ z hz⟩
  · filter_upwards [body_ae h c] with y hy using hy r
  · filter_upwards [face_ae h] with y hy using hy i r

theorem fixed_sites (h : Domain p s) (v : Visible p s) : Solution p ↔ rows p s = 0 :=
  ⟨fun he => captured he v,solve h⟩

end Kasumi.Validation

/-! The last family of rows is reserved for boundary data, constitutive
equations and geometry or material-map constraints. It can be infinite. -/
namespace Kasumi.Validation
open General Coupled MeasureTheory Filter Set Function Metric
open scoped Topology

structure Problem (B C E I J : Type*) [MeasurableSpace E] where
  field : B → Flow C E I
  sites : B → Sites C E
  extra : B → J → ℝ

variable {B C E I J : Type*} [MeasurableSpace E] [Fintype I]
  {P : Problem B C E I J} {x y a : B} {T : B → B} {n : ℕ} {r s q : ℝ}

def Problem.residual (P : Problem B C E I J) (x : B) : Row C E I ⊕ J → ℝ :=
  Sum.elim (rows (P.field x) (P.sites x)) (P.extra x)

theorem split_residual : P.residual x = 0 ↔
    rows (P.field x) (P.sites x) = 0 ∧ P.extra x = 0 := by
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (.inl i),funext fun j => congrFun h (.inr j)⟩
  rintro ⟨h,k⟩
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr j => exact congrFun k j

variable [Fintype C]

def Problem.Exact (P : Problem B C E I J) (x : B) :=
  Solution (P.field x) ∧ P.extra x = 0

theorem exact_of_zero (hd : Domain (P.field x) (P.sites x)) (h : P.residual x = 0) :
    P.Exact x :=
  let e := split_residual.mp h
  ⟨solve hd e.1,e.2⟩

theorem exact_iff (hd : Domain (P.field x) (P.sites x))
    (hv : Visible (P.field x) (P.sites x)) : P.Exact x ↔ P.residual x = 0 :=
  ⟨fun h => split_residual.mpr ⟨captured h.1 hv,h.2⟩,exact_of_zero hd⟩

section Guarantees

variable [MetricSpace B]

/-- For existence, control *all* residual rows on the inner ball,
including unused equations of an overdetermined correction. -/
structure Bounds (P : Problem B C E I J) (T : B → B) (a : B) (r : ℝ)
    (K : Row C E I ⊕ J → ℝ) : Prop where
  domain : ∀ z ∈ closedBall a r, Domain (P.field z) (P.sites z)
  control : ∀ z ∈ closedBall a r, ∀ i, |P.residual z i| ≤ K i * dist (T z) z

/-- For uniqueness, the converse must apply even when the given solution
was originally stated only up to null sets. -/
structure Consistent (P : Problem B C E I J) (T : B → B) (a : B) (s : ℝ) : Prop where
  visible : ∀ z ∈ closedBall a s, Visible (P.field z) (P.sites z)
  zero : ∀ z ∈ closedBall a s, P.residual z = 0 → T z = z

variable {K : Row C E I ⊕ J → ℝ}

theorem residual_zero (h : Bounds P T a r K) (hx : x ∈ closedBall a r) (hf : T x = x) :
    P.residual x = 0 := by
  funext i
  have b := h.control x hx i
  rw [hf,dist_self,mul_zero,abs_nonpos_iff] at b
  exact b

theorem consistency (h : Consistent P T a s) (hx : x ∈ closedBall a s) (he : P.Exact x) :
    T x = x := h.zero x hx (split_residual.mpr ⟨captured he.1 (h.visible x hx),he.2⟩)

structure Enclosed (P : Problem B C E I J) (T : B → B) (a : B) (n : ℕ)
    (r s q : ℝ) (x : B) : Prop where
  inside : x ∈ closedBall a r
  fixed : T x = x
  exact : P.Exact x
  radius : (1-q)*dist x a ≤ dist (T^[n] a) a
  after : ∀ z ∈ closedBall a s, (1-q)*dist z x ≤ dist (T^[n] z) z
  unique : ∀ z ∈ closedBall a s, P.Exact z → z = x
  convergence : Tendsto (fun k : ℕ => (T^[n])^[k] a) atTop (𝓝 x)

/-- The solution is built by completeness, before using any converse. -/
theorem existence [CompleteSpace B] (h : Block T a n r s q) (b : Bounds P T a r K) :
    ∃ x ∈ closedBall a r, P.Exact x ∧ (1-q)*dist x a ≤ dist (T^[n] a) a := by
  obtain ⟨u,hu,fu,du,_⟩ := block_solution h
  exact ⟨u,hu,exact_of_zero (b.domain _ hu) (residual_zero b hu fu),du⟩

theorem enclose [CompleteSpace B] (h : Block T a n r s q) (b : Bounds P T a r K)
    (c : Consistent P T a s) : ∃ x, Enclosed P T a n r s q x := by
  obtain ⟨u,hu,fu,du,uniq,conv⟩ := block_solution h
  exact ⟨u,hu,fu,exact_of_zero (b.domain _ hu) (residual_zero b hu fu),du,
    fun _ hy => distance h hy (closedBall_subset_closedBall h.nested hu) (iterate_fixed fu n),
    fun _ hy he => uniq _ hy (consistency c hy he),conv⟩

theorem wellposed_ball [CompleteSpace B] (h : Block T a n r s q) (b : Bounds P T a r K)
    (c : Consistent P T a s) : ∃! z, z ∈ closedBall a s ∧ P.Exact z := by
  obtain ⟨u,m⟩ := enclose h b c
  exact ⟨u,⟨closedBall_subset_closedBall h.nested m.inside,m.exact⟩,fun z hz =>
    m.unique z hz.1 hz.2⟩

/-- An a priori enclosure or an exclusion argument is needed to extend
the uniqueness statement beyond the larger ball and this parametrization. -/
theorem unparametrized (h : Enclosed P T a n r s q x)
    {classOf : Flow C E I → Prop} (hm : ∀ z ∈ closedBall a r, P.extra z = 0 → classOf (P.field z))
    (all : ∀ p, classOf p → Solution p →
      ∃ z ∈ closedBall a s, P.field z = p ∧ P.extra z = 0) :
    ∃! p, classOf p ∧ Solution p := by
  refine ⟨P.field x,⟨hm x h.inside h.exact.2,h.exact.1⟩,?_⟩
  rintro p ⟨hp,hs⟩
  obtain ⟨z,hz,rfl,he⟩ := all p hp hs
  rw [h.unique z hz ⟨hs,he⟩]

/-- If a different data set or numerical method fixes y, test the
discrepancy with the block of the original method on that field. -/
theorem changed_input (h : Enclosed P T a n r s q x)
    {U : B → B} (hy : y ∈ closedBall a s) (e : U y = y) :
    (1-q)*dist y x ≤ dist (T^[n] y) (U^[n] y) := by
  rw [iterate_fixed e]
  exact h.after y hy

theorem after_blocks (h : Block T a n r s q) (f : Enclosed P T a n r s q x)
    (hy : y ∈ closedBall a s) (k : ℕ) :
    dist (T^[n*k] y) x ≤ q^k * dist y x := by
  rw [iterate_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    have e := h.gain _ (((invariant h h.nested le_rfl).iterate k) hy) x
      (closedBall_subset_closedBall h.nested f.inside)
    rw [iterate_fixed f.fixed] at e
    exact e.trans (mul_le_mul_of_nonneg_left ih h.positive)

theorem finite_solve (h : Block T a n r s 0) (f : Enclosed P T a n r s 0 x)
    (hy : y ∈ closedBall a s) : T^[n] y = x := by
  have e := after_blocks h f hy 1
  simpa using e

end Guarantees

end Kasumi.Validation

/-! Material equations must relate the deformation gradient to an actual
map, not just to its own Eulerian transport equation. -/
namespace Kasumi.Validation.Material
open General Coupled Evolve.Solid Set MeasureTheory
open scoped Topology NNReal

def place (t : ℝ) (y : Vec) : X := Fin.cases t y
def velocity (b : Bulk.Field) (t : ℝ) (y : Vec) := b.v (place t y)
def density (b : Bulk.Field) (t : ℝ) (y : Vec) := b.ρ (place t y)

variable {t u v : ℝ} {y a : Vec} {b : Bulk.Field} {χ : Field}

theorem time_chart (t : ℝ) (y : Vec) : HasDerivAt (fun s => place s y) (basis 0) t := by
  apply hasDerivAt_pi.mpr
  intro j
  cases j using Fin.cases with
  | zero => simpa [place,basis,Pi.single_apply] using hasDerivAt_id' t
  | succ j => simpa [place,basis,Pi.single_apply] using hasDerivAt_const t (y j)

theorem space_chart (t : ℝ) (y : Vec) (k : Axis) :
    HasDerivAt (fun s : ℝ => place t (y + s • (Pi.single k 1 : Vec))) (basis k.succ) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  cases j using Fin.cases with
  | zero => simpa [place,basis,Pi.single_apply] using hasDerivAt_const (0:ℝ) t
  | succ j =>
    simpa [place,basis,Pi.single_apply,smul_eq_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single k 1 : Vec) j)).const_add (y j))

theorem place_diff (t : ℝ) (y : Vec) :
    DifferentiableAt ℝ (place t) y := by
  apply differentiableAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp [place]
  | succ j => simpa [place] using differentiableAt_apply j y

theorem continuity_row (h : ∀ k, DifferentiableAt ℝ (b.mass k) (place t y)) :
    residual (density b) (velocity b) t y = divergence b.mass (place t y) := by
  have z : deriv (fun s => density b s y) t = dx 0 (b.mass 0) (place t y) := by
    have ht := ((h 0).hasFDerivAt.comp_hasDerivAt t (time_chart t y)).deriv
    simpa [Bulk.Field.mass,density,dx,Function.comp_def] using ht
  rw [Evolve.Solid.residual,z,divergence,Fin.sum_univ_succ,trace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hdv : DifferentiableAt ℝ (fun z => density b t z • velocity b t z) y := by
    apply differentiableAt_pi.mpr
    intro j
    simpa [Bulk.Field.mass,Function.comp_def,density,velocity,smul_eq_mul] using
      (h j.succ).comp y (place_diff t y)
  have ht := hasDerivAt_pi.mp
    (show HasDerivAt (fun s : ℝ => density b t (y + s • (Pi.single i 1 : Vec)) •
        velocity b t (y + s • (Pi.single i 1 : Vec)))
      (fderiv ℝ (fun z => density b t z • velocity b t z) y (Pi.single i 1)) 0 from
      hdv.hasFDerivAt.hasLineDerivAt (Pi.single i 1)) i
  have hc := space_chart t y i
  have hc' : DifferentiableAt ℝ (b.mass i.succ)
      (place t (y + (0:ℝ) • (Pi.single i 1 : Vec))) := by simpa using h i.succ
  have hs := hc'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hc
  simp only [zero_smul,add_zero] at hs
  unfold gradient dx
  exact ht.unique (by simpa [Bulk.Field.mass,Function.comp_def,density,velocity,smul_eq_mul] using hs)

end Kasumi.Validation.Material

namespace Kasumi.Validation.Material
open General Coupled Evolve.Solid Set MeasureTheory Filter Function Metric
open scoped Topology NNReal

/-- Repeated applications allow multiple bodies. This parametrizes a
material patch that remains in a single solid cell. -/
structure Parcel (B C I : Type*) where
  c : C
  i : I
  u : ℝ
  v : ℝ
  labels : Set Vec
  start : Vec → Vec
  position : B → Field

inductive Equation
  | start (j : Axis)
  | velocity (j : Axis)
  | gradient (j k : Axis)

variable {B C E I J : Type*} [MeasurableSpace E]
  {p : Problem B C E I J} {d : Parcel B C I} {x : B}

def body (p : Problem B C E I J) (d : Parcel B C I) (x : B) :=
  (p.field x).field d.c d.i

def location (d : Parcel B C I) (x : B) (t : ℝ) (a : Vec) :=
  place t (d.position x t a)

def error (p : Problem B C E I J) (d : Parcel B C I) (x : B)
    (a : Vec) (t : ℝ) : Equation → ℝ
  | .start j => d.position x d.u a j - d.start a j
  | .velocity j => deriv (fun s => d.position x s a) t j - (body p d x).v (location d x t a) j
  | .gradient j k => gradient (d.position x) t a j k - (body p d x).F (location d x t a) j k

abbrev Probe (d : Parcel B C I) := (↥d.labels) × (↥(uIcc d.u d.v)) × Equation

def attach (p : Problem B C E I J) (d : Parcel B C I) : Problem B C E I (J ⊕ Probe d) where
  field := p.field
  sites := p.sites
  extra x := Sum.elim (p.extra x) (fun j => error p d x j.1.val j.2.1.val j.2.2)

theorem unpack : (attach p d).extra x = 0 ↔ p.extra x = 0 ∧
    ∀ a ∈ d.labels, ∀ t ∈ uIcc d.u d.v, ∀ e, error p d x a t e = 0 := by
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (.inl j),fun a ha t ht e =>
      congrFun h (.inr (⟨a,ha⟩,⟨t,ht⟩,e))⟩
  rintro ⟨h,z⟩
  funext j
  rcases j with i|⟨⟨a,ha⟩,⟨t,ht⟩,e⟩
  · exact congrFun h i
  · exact z a ha t ht e

/-- Only an actual solid patch counts. Null extensions, ambiguous cells and
trajectories lying outside the physical region cannot witness occupancy. -/
structure Occupied (p : Problem B C E I J) (d : Parcel B C I) (x : B) : Prop where
  nonempty : d.labels.Nonempty
  solid : (p.field x).phase d.c d.i = Phase.solid
  patch : ∀ a ∈ d.labels, ∀ t ∈ uIcc d.u d.v,
    let y := location d x t a
    y ∈ (p.field x).geo.zone ∧ y ∈ closure (interior (p.field x).geo.zone) ∧
    (p.field x).geo.cell d.c ∈ 𝓝[(p.field x).geo.zone] y ∧ y ∈ (p.field x).geo.cell d.c ∧
      ∀ c, y ∈ (p.field x).geo.cell c → c = d.c

structure Regular (p : Problem B C E I J) (d : Parcel B C I) (x : B) : Prop where
  occupied : Occupied p d x
  open_labels : IsOpen d.labels
  inside : ∀ a ∈ d.labels, ∀ t ∈ uIcc d.u d.v, location d x t a ∈ (p.sites x).bulk d.c
  smooth : ∀ a ∈ d.labels, ∀ t ∈ uIcc d.u d.v,
    ContDiffAt ℝ 2 (uncurry (d.position x)) (t,a)
  smooth_v : ∀ a ∈ d.labels, ∀ t ∈ uIcc d.u d.v,
    ContDiffAt ℝ 1 (uncurry (velocity (body p d x))) (t,d.position x t a)
  density_diff : ∀ a ∈ d.labels, ∀ t ∈ uIcc d.u d.v,
    DifferentiableAt ℝ (uncurry (density (body p d x))) (t,d.position x t a)

variable {a : Vec} {t : ℝ}

theorem placement (e : (attach p d).extra x = 0) (ha : a ∈ d.labels) :
    d.position x d.u a = d.start a := by
  funext j
  exact sub_eq_zero.mp ((unpack.mp e).2 a ha d.u left_mem_uIcc (.start j))

theorem compatible_gradient (e : (attach p d).extra x = 0) (ha : a ∈ d.labels)
    (ht : t ∈ uIcc d.u d.v) :
    gradient (d.position x) t a = (body p d x).F (location d x t a) := by
  funext j k
  exact sub_eq_zero.mp ((unpack.mp e).2 a ha t ht (.gradient j k))

theorem moves (e : (attach p d).extra x = 0) (h : Regular p d x) (ha : a ∈ d.labels)
    (ht : t ∈ uIcc d.u d.v) :
    MotionAt (d.position x) (velocity (body p d x)) t a := by
  refine ⟨h.smooth a ha t ht,?_,(slice ((h.smooth_v a ha t ht).differentiableAt le_rfl)).differentiableAt⟩
  filter_upwards [h.open_labels.mem_nhds ha] with b hb
  have hd : DifferentiableAt ℝ (fun s => d.position x s b) t :=
    ((h.smooth b hb t ht).differentiableAt (by norm_num)).comp t (f := fun s => (s,b))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t b)).differentiableAt
  refine hd.hasDerivAt.congr_deriv ?_
  funext j
  exact sub_eq_zero.mp ((unpack.mp e).2 b hb t ht (.velocity j))

variable [Fintype C] [Fintype I]

theorem transported (h : Regular p d x)
    (v : rows (p.field x) (p.sites x) = 0) (z : Domain (p.field x) (p.sites x))
    (ha : a ∈ d.labels) (ht : t ∈ uIcc d.u d.v) :
    Evolve.Solid.residual (density (body p d x)) (velocity (body p d x))
      t (d.position x t a) = 0 := by
  have hb := ((site_iff z).mp v).1 d.c _ (h.inside a ha t ht)
  rw [continuity_row (b := body p d x) (hb.laws d.i).regular.m]
  exact (hb.laws d.i).mass

end Kasumi.Validation.Material

namespace Kasumi.Validation.Material
open General Coupled Evolve.Solid Set MeasureTheory Filter Function Metric
open scoped Topology NNReal

variable {B C E I J : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
  {p : Problem B C E I J} {d : Parcel B C I} {x a : B} {K : ℝ≥0}
  {n : ℕ} {r s q : ℝ} {T : B → B}

structure Physical (p : Problem B C E I J) (d : Parcel B C I) (x : B) : Prop where
  occupied : Occupied p d x
  exact : p.Exact x
  initial : EqOn (d.position x d.u) d.start d.labels
  motion : ∀ b ∈ d.labels, ∀ t ∈ uIcc d.u d.v, MotionAt (d.position x) (velocity (body p d x)) t b
  gradients : ∀ b ∈ d.labels, ∀ t ∈ uIcc d.u d.v,
    (body p d x).F (location d x t b) = gradient (d.position x) t b
  mass : ∀ b ∈ d.labels, ∀ t ∈ uIcc d.u d.v,
    Evolve.Solid.residual (density (body p d x)) (velocity (body p d x))
      t (d.position x t b) = 0

theorem realize (h : Regular p d x) (e : (attach p d).Exact x)
    (f : Visible (p.field x) (p.sites x)) (z : Domain (p.field x) (p.sites x)) :
    Physical p d x :=
  ⟨h.occupied,⟨e.1,(unpack.mp e.2).1⟩,fun _ hb => placement e.2 hb,fun _ hb _ ht => moves e.2 h hb ht,
   fun _ hb _ ht => (compatible_gradient e.2 hb ht).symm,
   fun _ hb _ ht => transported h (captured e.1 f) z hb ht⟩

theorem positive_and_conserved (h : Physical p d x) (j : Regular p d x)
    {b : Vec} (hb : b ∈ d.labels)
    (hj : 0 < jac ((body p d x).F (location d x d.u b))) :
    0 < jac ((body p d x).F (location d x d.v b)) ∧
      (body p d x).ρ (location d x d.v b) * jac ((body p d x).F (location d x d.v b)) =
      (body p d x).ρ (location d x d.u b) * jac ((body p d x).F (location d x d.u b)) := by
  rw [h.gradients b hb d.v right_mem_uIcc,h.gradients b hb d.u left_mem_uIcc]
  rw [h.gradients b hb d.u left_mem_uIcc] at hj
  exact ⟨orientation (h.motion b hb) (fun t ht =>
      (dilation_continuous (h.motion b hb t ht) (j.smooth_v b hb t ht)).continuousWithinAt) hj,
    mass_constant (h.motion b hb) (j.density_diff b hb) (h.mass b hb)⟩

/-- Bounds are on the actual slice of the velocity field in the
selected solid cell. The measured parcel can have any measurable shape. -/
theorem parcel (h : Physical p d x) (j : Regular p d x)
    (ht : d.u ≤ d.v) {S : Set Vec} (hs : S ⊆ d.labels) (hm : MeasurableSet S)
    (hv : EvolveMotion.Spatial (velocity (body p d x)) K d.u d.v)
    (hi : InjOn d.start S)
    (hj : ∀ b ∈ S, 0 < jac ((body p d x).F (location d x d.u b)))
    (hf : IntegrableOn (density (body p d x) d.u) (d.start '' S)) :
    InjOn (d.position x d.v) S ∧
    IntegrableOn (density (body p d x) d.v) (d.position x d.v '' S) ∧
    (∫ y in d.position x d.v '' S, density (body p d x) d.v y) =
      ∫ y in d.start '' S, density (body p d x) d.u y := by
  have he : EqOn (d.position x d.u) d.start S := h.initial.mono hs
  have hin : InjOn (d.position x d.u) S := fun a ha b hb e =>
    hi ha hb ((he ha).symm.trans (e.trans (he hb)))
  have g := fun b hb => h.motion b (hs hb)
  rw [← he.image_eq] at hf ⊢
  refine ⟨parcel_injective ht hv g hin,parcel_mass ht hm hv hin ?_ g ?_
    (fun b hb => j.density_diff b (hs hb)) (fun b hb => h.mass b (hs hb)) hf⟩
  · intro b hb
    rw [← h.gradients b (hs hb) d.u left_mem_uIcc]
    exact hj b hb
  · exact fun b hb t ht' =>
      (dilation_continuous (g b hb t ht') (j.smooth_v b (hs hb) t ht')).continuousWithinAt

variable [MetricSpace B] [CompleteSpace B]

theorem solid_exists {L : Row C E I ⊕ (J ⊕ Probe d) → ℝ} (h : Block T a n r s q)
    (b : Bounds (attach p d) T a r L) (c : Consistent (attach p d) T a s)
    (reg : ∀ z ∈ closedBall a r, Regular p d z) :
    ∃ x, Enclosed (attach p d) T a n r s q x ∧ Physical p d x := by
  obtain ⟨z,m⟩ := enclose h b c
  exact ⟨z,m,realize (reg z m.inside) m.exact
    (c.visible z (closedBall_subset_closedBall h.nested m.inside)) (b.domain z m.inside)⟩

end Kasumi.Validation.Material

/-! One uncertainty can occur in several residual rows. Pull the
projection back to independent inputs before taking absolute values. -/
namespace Kasumi.Validation
open Coupled General Finset

variable {A B : Type*}

def pull (w : A →₀ ℝ) (G : A → B →₀ ℝ) : B →₀ ℝ :=
  Finsupp.linearCombination ℝ G w

theorem pull_value (w : A →₀ ℝ) (G : A → B →₀ ℝ) (u : B → ℝ) :
    projection (pull w G) u = projection w (fun a => projection (G a) u) := by
  unfold projection pull
  rw [Finsupp.linearCombination_apply ℝ (v := G) w,
      Finsupp.linearCombination_apply ℝ (v := fun a => Finsupp.linearCombination ℝ u (G a)) w]
  simp only [Finsupp.sum,map_sum,map_smul]

theorem shared_iff (w : A →₀ ℝ) (G : A → B →₀ ℝ) (c : B → ℝ)
    {ε : B → ℝ} (he : ∀ b, 0 ≤ ε b) (z D : ℝ) :
    (∀ u, Encloses u c ε → |projection w (fun a => projection (G a) u) - z| ≤ D) ↔
      |projection (pull w G) c - z| + width (pull w G) ε ≤ D := by
  simp only [← pull_value]
  exact projection_iff _ _ he _ _

theorem narrower (w : A →₀ ℝ) (G : A → B →₀ ℝ) {ε : B → ℝ} (he : ∀ b, 0 ≤ ε b) :
    width (pull w G) ε ≤ width w (fun a => width (G a) ε) := by
  have d := shared_iff w G 0 he (projection (pull w G) 0) (width w (fun a => width (G a) ε))
  simp only [sub_self,abs_zero,zero_add] at d
  refine d.mp fun u h => ?_
  rw [pull_value]
  exact projection_bound w (fun a => projection_bound (G a) h)

theorem tied (w : A →₀ ℝ) (f : A → B) (u : B → ℝ) :
    projection (w.mapDomain f) u = projection w (u ∘ f) :=
  Finsupp.linearCombination_mapDomain ℝ f w

theorem cancellation {i j : A} {f : A → B} (h : f i = f j) (x : ℝ) :
    Finsupp.mapDomain f (Finsupp.single i x + Finsupp.single j (-x)) = 0 := by
  rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.mapDomain_single,h,
    ← Finsupp.single_add,add_neg_cancel,Finsupp.single_zero]

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] [LinearOrder I]

def sorted : BulkRow I → BulkRow I
  | .reaction i j k => .reaction (min i j) (max i j) k
  | a => a

theorem sorted_same (p : Flow C E I) (c : C) (x : X) :
    bulkValue p c x ∘ sorted = bulkValue p c x := by
  funext a
  cases a with
  | reaction i j k =>
    rcases le_total i j with e|e
    · simp [sorted,min_eq_left e,max_eq_right e]
    · simp [sorted,min_eq_right e,max_eq_left e,bulkValue,add_comm]
  | _ => rfl

omit [Fintype I] in
theorem sorted_iff (w : BulkRow I →₀ ℝ) (y : BulkRow I → ℝ)
    {ε : BulkRow I → ℝ} (he : ∀ b, 0 ≤ ε b) (z D : ℝ) :
    (∀ u, Encloses u y ε → |projection w (u ∘ sorted) - z| ≤ D) ↔
      |projection (w.mapDomain sorted) y - z| + width (w.mapDomain sorted) ε ≤ D := by
  simp only [← tied]
  exact projection_iff _ _ he _ _

theorem sorted_projection (p : Flow C E I) (c : C) (x : X)
    (reg : ∀ i, (p.atPoint c x i).Regular) :
    ∑ i, (p.atPoint c x i).thermalRate =
      p.compression c x + p.drag c x + p.visc false c x + p.visc true c x +
        projection ((bodyWeights p c x).mapDomain sorted) (bulkValue p c x) := by
  rw [tied,sorted_same]
  exact body_projection p c x reg

omit [Fintype I] in
theorem opposing (i j : I) (k : Axis) (v : ℝ) :
    Finsupp.mapDomain sorted
      (Finsupp.single (.reaction i j k) (-v/2) + Finsupp.single (.reaction j i k) (v/2)) = 0 := by
  rw [show v/2 = -(-v/2) by ring]
  exact cancellation (by simp [sorted,min_comm,max_comm]) _

end Kasumi.Validation

namespace Kasumi.Validation.Moving
open General Coupled MeasureTheory Metric
open scoped ENNReal

theorem lp_from_moment {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    {μ : Measure Ω} {u v : Ω → Y} {n : ℕ} (hn : 0 < n) {D : ℝ≥0∞}
    (h : moment μ n u v ≤ D) (hf : D ≠ ⊤) (hm : AEStronglyMeasurable (u-v) μ) :
    MemLp (u-v) n μ ∧ eLpNorm (u-v) n μ ≤ D ^ (1/(n : ℝ)) := by
  have e : eLpNorm (u-v) n μ = (moment μ n u v) ^ (1/(n : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by exact_mod_cast hn.ne') (by simp),ENNReal.toReal_natCast]
    congr 1
    exact lintegral_congr fun x => by
      rw [Pi.sub_apply, ENNReal.rpow_natCast, ENNReal.ofReal_pow dist_nonneg,
          dist_eq_norm_sub, ofReal_norm_eq_enorm]
  have q : eLpNorm (u-v) n μ ≤ D ^ (1/(n : ℝ)) :=
    e.le.trans (ENNReal.rpow_le_rpow h (by positivity))
  exact ⟨⟨hm,q.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf)⟩,q⟩

theorem finite_budget (n : ℕ) (ε J : ℝ) {A : ℝ≥0∞} (h : A ≠ ⊤) (D : ℝ≥0∞) :
    budget n ε J A (min A D) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top h (min_le_left _ _))⟩

variable {C : Type} {B E I : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  {a x : B} {r L H : ℝ} {W : Set X} {m : Chart B C} {f : B → Flow C E I}

theorem state_measurable (g : Flow C E I) (μ : Measure X)
    (hc : ∀ c, MeasurableSet (g.geo.cell c))
    (hv : ∀ c, AEStronglyMeasurable (bulk g c) μ) :
    AEStronglyMeasurable (eulerian g) μ := by
  unfold eulerian assemble
  exact Finset.aestronglyMeasurable_sum _ fun i _ => (hv i).indicator (hc i)

namespace Stable

set_option maxRecDepth 4096 in
theorem lp (g : Stable a r W m) (hw : MeasurableSet W) (hf : volume W ≠ ⊤)
    (v : FieldControl (volume.restrict W) id m f a r L H)
    (hm : ∀ z ∈ closedBall a r, AEStronglyMeasurable (eulerian (f z)) (volume.restrict W))
    (hz : x ∈ closedBall a r) {n : ℕ} (hn : 0 < n) :
    let err := eulerian (f x) - eulerian (f a)
    MemLp err n (volume.restrict W) ∧
    eLpNorm err n (volume.restrict W) ≤
      budget n (L*r) H (volume W) (min (volume W) (m.plan a r).cost) ^ (1/(n : ℝ)) :=
  lp_from_moment hn (g.field_bound hw v hz n).2 (finite_budget _ _ _ hf _)
    ((hm _ hz).sub (hm _ (mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hz)))))

end Stable

end Kasumi.Validation.Moving

namespace Kasumi.Validation
open Coupled General MeasureTheory Metric
open scoped ENNReal

variable {C : Type} {B E I J A D : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace D]
  {P : Problem B C E I J} {a x : B} {T : B → B} {n : ℕ} {r s q : ℝ}
  {φ : Scalar} {W : Set X} {m : Moving.Chart B C} {L H : ℝ}
  {μ : Heat.Samples C A D} {Y : Heat.Coordinates C E A D} {δ : Heat.Tol C I A D}

/-- The same computed centre is used for the volume, moving-sheet and
residual budgets. All inputs concern a prescribed window or a parameter
ball. They make no reference to the fixed point. -/
structure Window (P : Problem B C E I J) (a : B) (r : ℝ) (φ : Scalar)
    (μ : Heat.Samples C A D) (Y : Heat.Coordinates C E A D)
    (δ : Heat.Tol C I A D) : Prop where
  active : ∃ y, 0 < φ y
  nonnegative : ∀ y, 0 ≤ φ y
  test : ∀ z ∈ closedBall a r, Test (P.field z).geo.zone φ
  finite : ∀ z ∈ closedBall a r, FiniteHeat (P.field z) φ
  inputs : ∀ z ∈ closedBall a r, ∃ Z, Heat.Inputs μ Z Y (P.field z) (P.field a) φ φ δ
  readable : Heat.Readable (P.field a) φ
  payable : Heat.Payable μ Y (P.field a) φ δ

/-- Even a nonzero Piola or transport jump is recorded by the
constituent equations. Only the homogeneous version needs compatibility. -/
structure Report (p v : Flow C E I) (φ : Scalar) (d e : Readouts) (β : Heat.Budget) : Prop where
  nominal : Heat.ReadingBounds d d e
  weak : ∀ w : General.Window.Mask C I, General.Window.System p w φ
  homogeneous : Compatible p → WeakSystem p φ
  signs : ∀ i, physical i → 0 ≤ p.eight φ d i
  sum : (∑ i, p.eight φ d i) = d.stopped + p.outflow φ - p.reversible φ
  intervals : ∀ u, Heat.ReadingBounds u d e → ∀ i,
    Heat.Gap (p.eight φ u i) (v.eight φ d i) (β.eight e i)
  refined : ∀ u, Heat.ReadingBounds u d e → ∀ i,
    let z := Heat.strip v φ β
    z.left d e i ≤ p.eight φ u i ∧ p.eight φ u i ≤ z.right d e i
  check : |v.imbalance φ| ≤ β.net + ∑ i, β.six i

theorem same_imbalance (v : Flow C E I) (φ : Scalar) :
    Heat.imbalance v φ = v.imbalance φ := by
  rw [Heat.imbalance_eq _ _ ⟨0,0,0⟩]
  simp [Flow.imbalance,Flow.eight,Fin.sum_univ_succ]
  ring

theorem nominal_reading (d e : Readouts)
    (h : 0 ≤ e.space ∧ 0 ≤ e.time ∧ 0 ≤ e.stopped) : Heat.ReadingBounds d d e :=
  ⟨by simpa [Heat.Gap] using h.1,by simpa [Heat.Gap] using h.2.1,
    by simpa [Heat.Gap] using h.2.2⟩

theorem report (f : Enclosed P T a n r s q x) (w : Window P a r φ μ Y δ)
    (d e : Readouts) (he : 0 ≤ e.space ∧ 0 ≤ e.time ∧ 0 ≤ e.stopped) :
    Report (P.field x) (P.field a) φ d e (Heat.budget μ Y (P.field a) φ δ) := by
  obtain ⟨Z,i⟩ := w.inputs x f.inside
  have sol := f.exact.1
  have t := w.test x f.inside
  have h := w.finite x f.inside
  refine ⟨nominal_reading d e he,fun u => General.Window.system u sol t,fun c => weak_system sol c t h,
    physical_sign sol w.nonnegative d,eight_balance sol t h d,?_,?_,?_⟩
  · exact fun _ u => (Heat.certify i sol t h w.readable w.payable u).1
  · exact fun _ u => (Heat.optimized i sol t h w.nonnegative w.readable w.payable u).1
  · rw [← same_imbalance]
    exact (Heat.certify i sol t h w.readable w.payable (Heat.reading_exact d)).2.2.2.2

/-- All conclusions use one and the same solution. Discontinuity
positions contribute to the volume norm and sheets have separate budgets. -/
theorem validate [CompleteSpace B]
    {K : Row C E I ⊕ J → ℝ} (h : Block T a n r s q) (b : Bounds P T a r K)
    (c : Consistent P T a s) (w : Window P a r φ μ Y δ) (d e : Readouts)
    (he : 0 ≤ e.space ∧ 0 ≤ e.time ∧ 0 ≤ e.stopped)
    (hw : MeasurableSet W) (g : Moving.Stable a r W m)
    (v : Moving.FieldControl (volume.restrict W) id m P.field a r L H) :
    ∃ x, Enclosed P T a n r s q x ∧
      Report (P.field x) (P.field a) φ d e (Heat.budget μ Y (P.field a) φ δ) ∧
      ((∑ i, (P.field a).eight φ d i) +
        estimate (P.field a) φ (rows (P.field a) (P.sites a)) =
          d.stopped + (P.field a).outflow φ - (P.field a).reversible φ) ∧
      (∀ᵐ y ∂volume.restrict W, ¬ (m.plan a r).uncertain y →
        dist (Moving.eulerian (P.field x) y) (Moving.eulerian (P.field a) y) ≤ L*r) ∧
      ∀ k : ℕ, Moving.moment (volume.restrict W) k
          (Moving.eulerian (P.field x)) (Moving.eulerian (P.field a)) ≤
        Moving.budget k (L*r) H (volume W) (min (volume W) (m.plan a r).cost) := by
  obtain ⟨z,u⟩ := enclose h b c
  have ha := mem_closedBall_self (x := a) h.radius
  exact ⟨z,u,report u w d e he,projected_ledger (b.domain a ha) (w.test a ha) (w.finite a ha) d,
    (g.field_bound hw v u.inside 1).1,fun k => (g.field_bound hw v u.inside k).2⟩

/- The measurable, finite-window specialization. Each ball hypothesis is
about reconstructions. In particular the target state is not an input. -/
set_option maxRecDepth 4096 in
theorem validate_lp [CompleteSpace B]
    {K : Row C E I ⊕ J → ℝ} (h : Block T a n r s q) (b : Bounds P T a r K)
    (c : Consistent P T a s) (w : Window P a r φ μ Y δ) (d e : Readouts)
    (he : 0 ≤ e.space ∧ 0 ≤ e.time ∧ 0 ≤ e.stopped)
    (hw : MeasurableSet W) (hf : volume W ≠ ⊤) (hs : Function.support φ ⊆ W)
    (g : Moving.Stable a r W m)
    (v : Moving.FieldControl (volume.restrict W) id m P.field a r L H)
    (hm : ∀ z ∈ closedBall a r,
      AEStronglyMeasurable (Moving.eulerian (P.field z)) (volume.restrict W)) :
    0 < volume W ∧ ∃ x, Enclosed P T a n r s q x ∧
      Report (P.field x) (P.field a) φ d e (Heat.budget μ Y (P.field a) φ δ) ∧
      ∀ k : ℕ, 0 < k →
      let err := Moving.eulerian (P.field x) - Moving.eulerian (P.field a)
      MemLp err k (volume.restrict W) ∧
      eLpNorm err k (volume.restrict W) ≤
        Moving.budget k (L*r) H (volume W) (min (volume W) (m.plan a r).cost) ^ (1/(k : ℝ)) := by
  obtain ⟨z,u⟩ := enclose h b c
  obtain ⟨y,hy⟩ := w.active
  have ht := w.test z u.inside
  have ho : IsOpen (Function.support φ) := ht.smooth.continuous.isOpen_support
  exact ⟨(ho.measure_pos volume ⟨y,hy.ne'⟩).trans_le (measure_mono hs),
    z,u,report u w d e he,fun _ hk => g.lp hw hf v hm u.inside hk⟩

end Kasumi.Validation

end

#print axioms Kasumi.Validation.invariant
#print axioms Kasumi.Validation.distance
#print axioms Kasumi.Validation.unique_iterate
#print axioms Kasumi.Validation.return_fixed
#print axioms Kasumi.Validation.block_solution
#print axioms Kasumi.Validation.advance
#print axioms Kasumi.Validation.center_mem
#print axioms Kasumi.Validation.lift_stage
#print axioms Kasumi.Validation.lift_drift
#print axioms Kasumi.Validation.lift_gain
#print axioms Kasumi.Validation.stage_certificate
#print axioms Kasumi.Validation.individual
#print axioms Kasumi.Validation.correction_dist
#print axioms Kasumi.Validation.correction_fix
#print axioms Kasumi.Validation.differential_gain
#print axioms Kasumi.Validation.newton_block
#print axioms Kasumi.Validation.newton_root
#print axioms Kasumi.Validation.two_gain
#print axioms Kasumi.Validation.alternate_block
#print axioms Kasumi.Validation.return_example
#print axioms Kasumi.Validation.no_return
#print axioms Kasumi.Validation.detect_support
#print axioms Kasumi.Validation.detect_cell
#print axioms Kasumi.Validation.detect_atom
#print axioms Kasumi.Validation.captured
#print axioms Kasumi.Validation.fixed_sites
#print axioms Kasumi.Validation.split_residual
#print axioms Kasumi.Validation.exact_of_zero
#print axioms Kasumi.Validation.exact_iff
#print axioms Kasumi.Validation.residual_zero
#print axioms Kasumi.Validation.consistency
#print axioms Kasumi.Validation.existence
#print axioms Kasumi.Validation.enclose
#print axioms Kasumi.Validation.wellposed_ball
#print axioms Kasumi.Validation.unparametrized
#print axioms Kasumi.Validation.changed_input
#print axioms Kasumi.Validation.after_blocks
#print axioms Kasumi.Validation.finite_solve
#print axioms Kasumi.Validation.Material.time_chart
#print axioms Kasumi.Validation.Material.space_chart
#print axioms Kasumi.Validation.Material.place_diff
#print axioms Kasumi.Validation.Material.continuity_row
#print axioms Kasumi.Validation.Material.unpack
#print axioms Kasumi.Validation.Material.placement
#print axioms Kasumi.Validation.Material.compatible_gradient
#print axioms Kasumi.Validation.Material.moves
#print axioms Kasumi.Validation.Material.transported
#print axioms Kasumi.Validation.Material.realize
#print axioms Kasumi.Validation.Material.positive_and_conserved
#print axioms Kasumi.Validation.Material.parcel
#print axioms Kasumi.Validation.Material.solid_exists
#print axioms Kasumi.Validation.pull_value
#print axioms Kasumi.Validation.shared_iff
#print axioms Kasumi.Validation.narrower
#print axioms Kasumi.Validation.tied
#print axioms Kasumi.Validation.cancellation
#print axioms Kasumi.Validation.sorted_same
#print axioms Kasumi.Validation.sorted_iff
#print axioms Kasumi.Validation.sorted_projection
#print axioms Kasumi.Validation.opposing
#print axioms Kasumi.Validation.Moving.lp_from_moment
#print axioms Kasumi.Validation.Moving.finite_budget
#print axioms Kasumi.Validation.Moving.state_measurable
#print axioms Kasumi.Validation.Moving.Stable.lp
#print axioms Kasumi.Validation.same_imbalance
#print axioms Kasumi.Validation.nominal_reading
#print axioms Kasumi.Validation.report
#print axioms Kasumi.Validation.validate
#print axioms Kasumi.Validation.validate_lp
