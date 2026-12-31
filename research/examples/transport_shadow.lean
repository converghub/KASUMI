import transport_components
import transport_onset
import transport_selector

/-! One terminal selector for independent signed errors on a finite closed cover. -/
noncomputable section

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C I : Type*} [Finite C] [Finite I]

/-- Shift the initial instant of a comparison into the observation interval. -/
theorem segment {A : C → Set ℝ} {s t K : ℝ} {f : C → I → ℝ → ℝ}
    (hc : ∀ c, IsClosed (A c))
    (hv : ∀ u ∈ Icc s t, ∃ c, u ∈ A c)
    (hf : ∀ c i u, u ∈ Icc s t → u ∈ A c → DifferentiableAt ℝ (f c i) u)
    (hm : ∀ c d i u, u ∈ Icc s t → u ∈ A c → u ∈ A d → f c i u = f d i u)
    (hi : ∀ c i, s ∈ A c → f c i s ≤ 0)
    (step : ∀ c i u, u ∈ Icc s t → u ∈ A c → 0 < f c i u →
      (∀ j, f c j u ≤ f c i u) →
      ∃ r, HasDerivAt (f c i) r u ∧ r ≤ K * f c i u) :
    ∀ c i u, u ∈ Icc s t → u ∈ A c → f c i u ≤ 0 := by
  let p := fun u : ℝ => u+s
  have a (u) (h : u ∈ Icc 0 (t-s)) : p u ∈ Icc s t :=
    ⟨le_add_of_nonneg_left h.1,le_sub_iff_add_le.mp h.2⟩
  have dp (u) : HasDerivAt p 1 u := (hasDerivAt_id' u).add_const s
  have cp : Continuous p := continuous_id.add continuous_const
  have h : ∀ c i u, u ∈ Icc 0 (t-s) → p u ∈ A c → f c i (p u) ≤ 0 := by
    refine closed_comparison (K:=K) (A:=fun c => p ⁻¹' A c) (f:=fun c i => f c i ∘ p)
      (fun c => (hc c).preimage cp) (fun u hu => hv _ (a _ hu))
      (fun c i u hu => ((hf c i _ (a u hu.1) hu.2).continuousAt.comp
        cp.continuousAt).continuousWithinAt)
      (fun c d i u hu hx hy => hm c d i _ (a _ hu) hx hy) ?_ ?_
    · simpa [p] using hi
    intro c i u hu h₁ h₂ h₃
    obtain ⟨r,k,g⟩ := step c i _ (a _ hu) h₁ h₂ h₃
    exact ⟨r,(k.comp u (dp u)).congr_deriv (mul_one _),g⟩
  intro c i u hu hx
  have k : p (u-s) = u := sub_add_cancel _ _
  simpa only [k] using h c i (u-s) ⟨sub_nonneg.mpr hu.1,sub_le_sub_right hu.2 s⟩
    (show p (u-s) ∈ A c from k.symm ▸ hx)

theorem above_root {x h b : ℝ} (hp : 0 < b) (hh : b ≤ h) (hx : h^2 ≤ x) :
    Real.sqrt x - h ≤ (x-h^2)/b := by
  have hu : h ≤ Real.sqrt x := (Real.le_sqrt (hp.le.trans hh) ((sq_nonneg _).trans hx)).mpr hx
  rw [le_div_iff₀ hp]
  have g := mul_le_mul_of_nonneg_left (show b ≤ Real.sqrt x + h from
    hh.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) (sub_nonneg.mpr hu)
  linarith only [g,Real.sq_sqrt ((sq_nonneg _).trans hx)]

theorem below_root {x h b : ℝ} (hp : 0 < b) (hh : b ≤ h) (hx : x ≤ h^2) :
    h - Real.sqrt x ≤ (h^2-x)/b := by
  have hu := Real.sqrt_le_iff.mpr ⟨hp.le.trans hh,hx⟩
  rw [le_div_iff₀ hp]
  have g := mul_le_mul_of_nonneg_left (show b ≤ Real.sqrt x + h from
    hh.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) (sub_nonneg.mpr hu)
  have hs : x ≤ (Real.sqrt x)^2 := by
    rcases le_total 0 x with n|n
    · exact (Real.sq_sqrt n).ge
    exact n.trans (sq_nonneg _)
  linarith only [g,hs]

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

def charge (α t : ℝ) := α*amplitude t
def rate (α t : ℝ) := α*speed t
def mean (v : Bool → ℝ → ℝ) (t : ℝ) := (v false t+v true t)/2
def forcing (α t y : ℝ) := 2*rate α t*Trigger.shape 0 y

structure PairTrace (A : C → Set ℝ) (f : C → Bool → ℝ → ℝ) (α η ε : ℝ) : Prop where
  level : α ∈ Icc (0:ℝ) 1
  initial : 0 ≤ η
  error : 0 ≤ ε
  closed : ∀ c, IsClosed (A c)
  cover : ∀ t ∈ Icc 0 1, ∃ c, t ∈ A c
  same : ∀ c d i t, t ∈ Icc 0 1 → t ∈ A c → t ∈ A d → f c i t = f d i t
  start : ∀ c i, 0 ∈ A c → |f c i 0| ≤ η
  step : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c →
    ∃ r, HasDerivAt (f c i) r t ∧ |r-forcing α t (mean (f c) t)| ≤ ε

theorem charge_rate (α t : ℝ) : HasDerivAt (charge α) (rate α t) t :=
  (amplitude_rate t).const_mul α

theorem charge_range (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    charge α t ∈ Icc (0:ℝ) (1/8) :=
  ⟨mul_nonneg ha.1 (amplitude_nonneg _),
    (mul_le_of_le_one_left (amplitude_nonneg t) ha.2).trans (amplitude_small ht)⟩

theorem rate_range (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    2 * rate α t ∈ Icc (0:ℝ) 1 := by
  unfold rate
  have h := (mul_le_of_le_one_left (speed_range ht).1 ha.2).trans (speed_range ht).2
  exact ⟨mul_nonneg zero_le_two (mul_nonneg ha.1 (speed_range ht).1),by linarith only [h]⟩

theorem increasing (ha : α ∈ Icc (0:ℝ) 1) : MonotoneOn (charge α) (Icc (0:ℝ) 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t _ => (charge_rate α t).continuousAt.continuousWithinAt)
    (fun t _ => (charge_rate α t).hasDerivWithinAt)
    (fun _ h => mul_nonneg ha.1 (speed_range (interior_subset h)).1)

theorem active (ht : t ≤ 1/4) : Trigger.shape 0 t = Real.sqrt t := by
  rcases le_total 0 t with h|h
  · exact active_root h ht
  exact (shape_bounds _).2.antisymm
    ((Real.sqrt_eq_zero_of_nonpos h).trans_le (shape_bounds _).1)

namespace PairTrace

variable (p : PairTrace A f α η ε)
include p

theorem diff (i : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    DifferentiableAt ℝ (f c i) t := by
  obtain ⟨_,h,_⟩ := p.step c i t ht hc
  exact h.differentiableAt

theorem mean_rate (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    ∃ r, HasDerivAt (mean (f c)) r t ∧ |r-forcing α t (mean (f c) t)| ≤ ε := by
  obtain ⟨u,g,e⟩ := p.step c false t ht hc
  obtain ⟨v,h,b⟩ := p.step c true t ht hc
  exact ⟨_,(g.add h).div_const 2,abs_le.mpr (by constructor <;>
    linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp b).1,(abs_le.mp b).2])⟩

theorem mean_same (ht : t ∈ Icc 0 1) (hc : t ∈ A c) (hd : t ∈ A d) :
    mean (f c) t = mean (f d) t := by
  rw [mean,mean,p.same c d true t ht hc hd,p.same c d false t ht hc hd]

theorem mean_diff (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    DifferentiableAt ℝ (mean (f c)) t := by
  obtain ⟨_,h,_⟩ := p.mean_rate ht hc
  exact h.differentiableAt

variable [Finite C]

end PairTrace

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

namespace PairTrace

variable (p : PairTrace A f α η ε)
include p
variable [Finite C]

theorem spread (i j : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    f c i t - f c j t ≤ 2*(η+ε*t) := by
  let z := fun d (_ : Unit) u => f d i u - f d j u - 2*(η+ε*u)
  suffices h : ∀ d l u, u ∈ Icc 0 1 → u ∈ A d → z d l u ≤ 0 from
    sub_nonpos.mp (h c () t ht hc)
  refine segment (K:=0) (f:=z) p.closed p.cover ?_ ?_ ?_ ?_
  · intro d _ u hu hd
    exact ((p.diff i hu hd).sub (p.diff j hu hd)).sub (by fun_prop)
  · intro d e _ u hu hd he
    unfold z
    rw [p.same d e i u hu hd he,p.same d e j u hu hd he]
  · intro d _ hd
    unfold z
    linarith only [(abs_le.mp (p.start d i hd)).2,(abs_le.mp (p.start d j hd)).1]
  intro d _ u hu hd _ _
  obtain ⟨r,v,e⟩ := p.step d i _ hu hd
  obtain ⟨q,w,k⟩ := p.step d j _ hu hd
  refine ⟨_,(v.sub w).sub ((((hasDerivAt_id' u).const_mul ε).const_add η).const_mul 2),?_⟩
  linarith only [(abs_le.mp e).2,(abs_le.mp k).1]

theorem offset_bound (i : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    |f c i t - mean (f c) t| ≤ η+ε*t := by
  rw [mean,abs_le]
  cases i <;> constructor <;>
    linarith only [p.spread false true ht hc,p.spread true false ht hc]

theorem bottom (i : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    -(η+ε*t) ≤ f c i t := by
  let z := fun d j u => -(η+ε*u) - f d j u
  suffices h : ∀ d j u, u ∈ Icc 0 1 → u ∈ A d → z d j u ≤ 0 from
    sub_nonpos.mp (h c i t ht hc)
  refine segment (K:=0) (f:=z) p.closed p.cover ?_ ?_ ?_ ?_
  · exact fun d j u hu hd => DifferentiableAt.sub (by fun_prop) (p.diff j hu hd)
  · intro d e j u hu hd he
    unfold z
    rw [p.same d e j u hu hd he]
  · intro d j hd
    unfold z
    linarith only [(abs_le.mp (p.start d j hd)).1]
  intro d j u hu hd _ _
  obtain ⟨r,v,e⟩ := p.step d j _ hu hd
  refine ⟨_,(((hasDerivAt_id' u).const_mul ε).const_add η).neg.sub v,?_⟩
  have k : 0 ≤ forcing α u (mean (f d) u) :=
    mul_nonneg (rate_range p.level hu).1 (shape_bounds _).1
  linarith only [k,(abs_le.mp e).1]


theorem peak (i : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) (hm : 0 < m)
    (hb : η + ε*t ≤ m) :
    f c i t ≤ (charge α t + Real.sqrt m)^2 := by
  let z := fun d j u => f d j u -
    ((charge α u)^2+2*charge α u*Real.sqrt m+(η+ε*u))
  have sub {u} (hu : u ∈ Icc 0 t) : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
  have pay {u} (hu : u ∈ Icc 0 t) :=
    (add_le_add (le_refl η) (mul_le_mul_of_nonneg_left hu.2 p.error)).trans hb
  suffices h : ∀ d j u, u ∈ Icc 0 t → u ∈ A d → z d j u ≤ 0 by
    have g := h c i t (right_mem_Icc.mpr ht.1) hc
    unfold z at g
    linarith only [g,hb,Real.sq_sqrt hm.le]
  have root := Real.sqrt_pos.mpr hm
  have db (u) := (((charge_rate α u).pow 2).add
    (((charge_rate α u).const_mul 2).mul_const (Real.sqrt m))).add
    (((hasDerivAt_id' u).const_mul ε).const_add η)
  refine segment (K:=1/Real.sqrt m) (f:=z) p.closed (fun u hu => p.cover u (sub hu))
    (fun _ j _ hu h => (p.diff j (sub hu) h).sub (db _).differentiableAt) ?_ ?_ ?_
  · intro d e j u hu hd he
    unfold z
    rw [p.same d e j u (sub hu) hd he]
  · intro d j hd
    simpa [z,charge,amplitude_zero] using (abs_le.mp (p.start d j hd)).2
  intro d j u hu hd hn mx
  have h₀ := sub hu
  obtain ⟨r,dr,er⟩ := p.step d j _ h₀ hd
  refine ⟨_,dr.sub (db u),?_⟩
  have le (k) : f d k u ≤ f d j u := (sub_le_sub_iff_right _).mp (mx k)
  have mu : mean (f d) u ≤ f d j u := by
    unfold mean
    linarith only [le false,le true]
  have h₁ := (charge_range p.level h₀).1
  have k : (f d j u-(charge α u+Real.sqrt m)^2) ≤ z d j u := by
    unfold z
    linarith only [pay hu,Real.sq_sqrt hm.le]
  have b₀ : Trigger.shape 0 (mean (f d) u) - (charge α u+Real.sqrt m) ≤
      z d j u / Real.sqrt m := by
    apply le_trans (sub_le_sub_right ((shape_bounds _).2.trans (Real.sqrt_le_sqrt mu)) _)
    rcases le_total (f d j u) ((charge α u+Real.sqrt m)^2) with e|e
    · exact (sub_nonpos.mpr (Real.sqrt_le_iff.mpr ⟨add_nonneg h₁ root.le,e⟩)).trans
        (div_nonneg hn.le root.le)
    exact (above_root root (le_add_of_nonneg_left h₁) e).trans (div_le_div_of_nonneg_right k root.le)
  have k₀ := rate_range p.level h₀
  have g := (mul_le_mul_of_nonneg_left b₀ k₀.1).trans
    (mul_le_of_le_one_left (div_nonneg hn.le root.le) k₀.2)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have q := (abs_le.mp er).2
  unfold forcing at q
  rw [div_eq_inv_mul] at g
  rw [one_div]
  linarith only [g,q]

end PairTrace

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

namespace PairTrace

variable (p : PairTrace A f α η ε)
include p
variable [Finite C]

theorem active_band (hb : η+ε ≤ 1/16) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) :
    mean (f c) t ≤ 1/4 := by
  have pay := (add_le_add (le_refl η) (mul_le_of_le_one_right p.error ht.2)).trans hb
  have h (i : Bool) : f c i t ≤ 1/4 := by
    refine (p.peak i ht hc (by norm_num) pay).trans ?_
    have e : Real.sqrt (1/16) ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    obtain ⟨m,n⟩ := charge_range p.level ht
    exact (pow_le_pow_left₀ (add_nonneg m (Real.sqrt_nonneg _)) (add_le_add n e) 2).trans
      (by norm_num)
  unfold mean
  linarith only [h true,h false]

theorem toward_final (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    {v : ℝ} (hv : 0 < v) (hb : mean (f c) s + ε*(1-s) ≤ v^2) :
    mean (f d) 1 ≤ (charge α 1-charge α s+v)^2 := by
  let q (u) := charge α u - charge α s + v
  let z := fun j (_ : Unit) u => mean (f j) u - (q u ^ 2 - ε*(1-u))
  have clip {u} (hu : u ∈ Icc s 1) : u ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hu.1,hu.2⟩
  have dq (u) : HasDerivAt q (rate α u) u := ((charge_rate α u).sub_const _).add_const _
  have db (u) := ((dq u).pow 2).sub (((hasDerivAt_id' u).const_sub 1).const_mul ε)
  suffices h : ∀ j i u, u ∈ Icc s 1 → u ∈ A j → z j i u ≤ 0 by
    simpa [z,q] using h d () 1 (right_mem_Icc.mpr hs.2) hd
  refine segment (K:=1/v) (f:=z) p.closed (fun _ u => p.cover _ (clip u))
    (fun _ _ _ u h => (p.mean_diff (clip u) h).sub (db _).differentiableAt) ?_ ?_ ?_
  · intro a b i t ht ha he
    unfold z
    rw [p.mean_same (clip ht) ha he]
  · intro a i ha
    simp only [z,q,sub_self,zero_add,p.mean_same hs ha hc]
    linarith only [hb]
  intro a i t ht ha k _
  obtain ⟨r,g,w⟩ := p.mean_rate (clip ht) ha
  have hq : v ≤ q t := le_add_of_nonneg_left
    (sub_nonneg.mpr (increasing p.level hs (clip ht) ht.1))
  have m : mean (f a) t - (q t)^2 ≤ z a i t := by
    unfold z
    exact sub_le_sub_left (sub_le_self _ (mul_nonneg p.error (sub_nonneg.mpr ht.2))) _
  have e : Trigger.shape 0 (mean (f a) t) - q t ≤ z a i t / v := by
    refine (sub_le_sub_right (shape_bounds _).2 _).trans ?_
    rcases le_total (mean (f a) t) ((q t)^2) with b|b
    · exact (sub_nonpos.mpr (Real.sqrt_le_iff.mpr ⟨hv.le.trans hq,b⟩)).trans
        (div_nonneg k.le hv.le)
    exact (above_root hv hq b).trans (div_le_div_of_nonneg_right m hv.le)
  have rv := rate_range p.level (clip ht)
  have h := (mul_le_mul_of_nonneg_left e rv.1).trans
    (mul_le_of_le_one_left (div_nonneg k.le hv.le) rv.2)
  refine ⟨_,g.sub (db t),?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have law := (abs_le.mp w).2
  unfold forcing at law
  rw [div_eq_inv_mul] at h
  rw [one_div]
  linarith only [law,h]

theorem reverse_low (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d) :
    Evolve.start (charge α s - delay (charge α 1) (mean (f d) 1)) ≤
      max (mean (f c) s+ε*(1-s)) 0 := by
  let x := max (mean (f c) s+ε*(1-s)) 0
  have h : 0 ≤ x := le_max_right _ _
  have w : max (charge α s - delay (charge α 1) (mean (f d) 1)) 0 ≤ Real.sqrt x := by
    refine max_le ?_ (Real.sqrt_nonneg _)
    by_contra! h₀
    obtain ⟨v,hv,ht⟩ := exists_between h₀
    have vp := (Real.sqrt_nonneg x).trans_lt hv
    have initial := (le_max_left _ _).trans ((Real.sqrt_le_iff.mp hv.le).2)
    have y := p.toward_final hs hc hd vp initial
    have m : Real.sqrt (mean (f d) 1) ≤ charge α 1-charge α s+v :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg
        (sub_nonneg.mpr (increasing p.level hs end_time hs.2)) vp.le,y⟩
    unfold delay at ht
    linarith only [ht,m,le_max_left (charge α 1 - Real.sqrt (mean (f d) 1)) 0]
  exact (Real.le_sqrt (le_max_right _ _) h).mp w

end PairTrace

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

namespace PairTrace

variable (p : PairTrace A f α η ε)
include p
variable [Finite C]
theorem forward_gain (small : η+ε ≤ 1/16) (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    {v : ℝ} (hv : 0 < v) (hb : v^2 ≤ mean (f c) s - ε*(1-s)) :
    (charge α 1-charge α s+v)^2 ≤ mean (f d) 1 := by
  let q (u) := charge α u - charge α s + v
  let z := fun j (_ : Unit) u => (q u ^ 2 + ε*(1-u)) - mean (f j) u
  have clip {u} (hu : u ∈ Icc s 1) : u ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hu.1,hu.2⟩
  have dq (u) : HasDerivAt q (rate α u) u := ((charge_rate α u).sub_const _).add_const _
  have db (u) := ((dq u).pow 2).add (((hasDerivAt_id' u).const_sub 1).const_mul ε)
  suffices h : ∀ j i u, u ∈ Icc s 1 → u ∈ A j → z j i u ≤ 0 by
    simpa [z,q] using h d () 1 (right_mem_Icc.mpr hs.2) hd
  refine segment (K:=1/v) (f:=z) p.closed (fun _ u => p.cover _ (clip u))
    (fun _ _ _ u h => (db _).differentiableAt.sub (p.mean_diff (clip u) h)) ?_ ?_ ?_
  · intro a b i t ht ha he
    unfold z
    rw [p.mean_same (clip ht) ha he]
  · intro a i ha
    simp only [z,q,sub_self,zero_add,p.mean_same hs ha hc]
    linarith only [hb]
  intro a i t ht ha k _
  obtain ⟨r,g,w⟩ := p.mean_rate (clip ht) ha
  have hq : v ≤ q t := le_add_of_nonneg_left
    (sub_nonneg.mpr (increasing p.level hs (clip ht) ht.1))
  have m : (q t)^2 - mean (f a) t ≤ z a i t :=
    sub_le_sub_right (le_add_of_nonneg_right (mul_nonneg p.error (sub_nonneg.mpr ht.2))) _
  have e : q t - Trigger.shape 0 (mean (f a) t) ≤ z a i t / v := by
    rw [active (p.active_band small (clip ht) ha)]
    rcases le_total ((q t)^2) (mean (f a) t) with b|b
    · exact (sub_nonpos.mpr ((Real.le_sqrt (hv.le.trans hq)
        ((sq_nonneg _).trans b)).mpr b)).trans (div_nonneg k.le hv.le)
    exact (below_root hv hq b).trans (div_le_div_of_nonneg_right m hv.le)
  have rv := rate_range p.level (clip ht)
  have h := (mul_le_mul_of_nonneg_left e rv.1).trans
    (mul_le_of_le_one_left (div_nonneg k.le hv.le) rv.2)
  refine ⟨_,(db t).sub g,?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have law := (abs_le.mp w).1
  unfold forcing at law
  rw [div_eq_inv_mul] at h
  rw [one_div]
  linarith only [law,h]

theorem reverse_high (small : η+ε ≤ 1/16) (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    (k : Real.sqrt (mean (f d) 1) ≤ charge α 1) :
    mean (f c) s - Evolve.start (charge α s - delay (charge α 1) (mean (f d) 1)) ≤
      ε*(1-s) := by
  rw [delay,max_eq_left (sub_nonneg.mpr k),Evolve.start]
  rcases le_or_gt (mean (f c) s) (ε*(1-s)) with h|h
  · exact (sub_le_self _ (sq_nonneg _)).trans h
  have vp := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have y := p.forward_gain small hs hc hd vp (Real.sq_sqrt (sub_nonneg.mpr h.le)).le
  have g := (Real.le_sqrt (add_nonneg (sub_nonneg.mpr (increasing p.level hs end_time hs.2)) vp.le)
    ((sq_nonneg _).trans y)).mpr y
  have a : Real.sqrt (mean (f c) s-ε*(1-s)) ≤
      max (charge α s-(charge α 1 - Real.sqrt (mean (f d) 1))) 0 :=
    (show Real.sqrt (mean (f c) s-ε*(1-s)) ≤
      charge α s-(charge α 1-Real.sqrt (mean (f d) 1)) by linarith only [g]).trans (le_max_left _ _)
  linarith only [(Real.sqrt_le_iff.mp a).2]

end PairTrace

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

namespace PairTrace

variable (p : PairTrace A f α η ε)
include p
variable [Finite C]

theorem project_error (small : η+ε ≤ 1/16) (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    {w e R : ℝ} (h₀ : 0 ≤ w) (hl : w ≤ delay (charge α 1) (mean (f d) 1))
    (hu : delay (charge α 1) (mean (f d) 1) ≤ w+e)
    (hR : η+ε+2*charge α s*e ≤ R) (i : Bool)
    (right : f c i s - (charge α s)^2 ≤ R) :
    |f c i s - Evolve.start (charge α s - w)| ≤ R := by
  have ha := (charge_range p.level hs).1
  have he : 0 ≤ e := by linarith only [hl,hu]
  have read := p.offset_bound i hs hc
  apply abs_sub_le_iff.mpr
  constructor
  · rcases le_total (Real.sqrt (mean (f d) 1)) (charge α 1) with b|b
    · have a := start_mono (sub_le_sub_left hl (charge α s))
      have n : 0 ≤ 2*charge α s*e := by positivity
      linarith only [a,n,(abs_le.mp read).2,p.reverse_high small hs hc hd b,hR]
    rw [delay,max_eq_right (sub_nonpos.mpr b)] at hl
    rwa [hl.antisymm h₀,sub_zero,Evolve.start,max_eq_left ha]
  have v := TransportSelector.shift_cost ha h₀ hl hu
  have g := p.reverse_low hs hc hd
  rcases le_total 0 (mean (f c) s + ε*(1-s)) with j|j
  · rw [max_eq_left j] at g
    linarith only [v,g,(abs_le.mp read).1,hR]
  rw [max_eq_right j] at g
  linarith only [v,g,p.bottom i hs hc,hR,mul_le_of_le_one_right p.error hs.2]

theorem combined (hm : m ∈ Ioc (0:ℝ) (1/16)) (hb : η+ε ≤ m)
    (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    {w : ℝ} (h₀ : 0 ≤ w) (hl : w ≤ delay (charge α 1) (mean (f d) 1))
    (hu : delay (charge α 1) (mean (f d) 1) ≤ w+Real.sqrt m)
    (i : Bool) : |f c i s - Evolve.start (charge α s-w)| ≤ tubeRadius m := by
  have e := mul_le_mul_of_nonneg_right (charge_range p.level hs).2 (Real.sqrt_nonneg m)
  refine p.project_error (hb.trans hm.2) hs hc hd h₀ hl hu ?_ i ?_
  · unfold tubeRadius
    linarith only [e,hb]
  have pay := (add_le_add (le_refl η) (mul_le_of_le_one_right p.error hs.2)).trans hb
  have g := p.peak i hs hc hm.1 pay
  unfold tubeRadius
  linarith only [g,e,Real.sq_sqrt hm.1.le]

end PairTrace

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

open TransportOnset

variable {τ : ℝ}

theorem scale_charge (ht : 0 < t) (α : ℝ) : TransportOnset.weight t * charge α t = α/4 := by
  unfold TransportOnset.weight charge amplitude
  field_simp
  ring

theorem scale_rate (ht : 0 < t) (α : ℝ) : TransportOnset.weight t * rate α t = 2/t^3*charge α t := by
  unfold TransportOnset.weight rate speed charge amplitude
  field_simp
  ring

namespace PairTrace
variable (p : PairTrace A f α 0 (τ^3)) (small : τ ∈ Ioc (0:ℝ) (1/4))
include p small
variable [Finite C]

theorem starting (i : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) (h : t ≤ 4*τ) :
    f c i t - (charge α t)^2 ≤ 4*charge α t*τ^2 + 4*τ^4 := by
  have hp := small.1
  have m : 0+(τ^3)*t ≤ (2*τ^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ τ^3)]
  have k := p.peak i ht hc (by positivity) m
  rw [Real.sqrt_sq (by positivity)] at k
  linarith only [k]

theorem initial_estimate (i : Bool) (hc : 4*τ ∈ A c) :
    TransportOnset.weight (4*τ) * (f c i (4*τ) - (charge α (4*τ))^2) ≤ ceiling τ (4*τ) := by
  have h := small.1
  have k : 4*τ ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [small.2]⟩
  have e := mul_le_mul_of_nonneg_left (p.starting small i k hc le_rfl) (weight_pos (4*τ)).le
  have q : TransportOnset.weight (4*τ) * (4*τ^4) = 4*τ^4 + τ^2/4 := by
    unfold TransportOnset.weight
    field_simp
    ring
  have g : ceiling τ (4*τ) = 5*τ^2/4 + 4*τ^4 := by
    unfold ceiling
    field_simp
    ring
  rw [g]
  have w : TransportOnset.weight (4*τ) * charge α (4*τ) ≤ 1/4 :=
    (scale_charge (show 0 < 4*τ by positivity) α).trans_le
      (div_le_div_of_nonneg_right p.level.2 (by norm_num))
  linarith only [e,q,mul_le_mul_of_nonneg_right w (sq_nonneg τ)]


theorem later (i : Bool) (ht : t ∈ Icc 0 1) (hc : t ∈ A c) (h : 4*τ ≤ t) :
    f c i t - (charge α t)^2 ≤ 3*τ^2/4 := by
  have hp := small.1
  let z := fun d j u => TransportOnset.weight u * (f d j u - (charge α u)^2) - ceiling τ u
  have pos {u} (a : u ∈ Icc (4*τ) t) : 0 < u := lt_of_lt_of_le (by positivity) a.1
  have clip {u} (a : u ∈ Icc (4*τ) t) : u ∈ Icc (0:ℝ) 1 :=
    ⟨(pos a).le,a.2.trans ht.2⟩
  suffices k : ∀ d j u, u ∈ Icc (4*τ) t → u ∈ A d → z d j u ≤ 0 by
    have e := sub_nonpos.mp (k c i t (right_mem_Icc.mpr h) hc)
    have g := pos (right_mem_Icc.mpr h)
    apply le_of_mul_le_mul_left _ (weight_pos t)
    exact (e.trans (ceiling_le hp g ht.2)).trans
      ((show 3*τ^2/2 = 2*(3*τ^2/4) by ring).trans_le
        (mul_le_mul_of_nonneg_right (weight_ge g ht.2) (by positivity)))
  refine segment (K:=0) (f:=z) p.closed (fun _ hu => p.cover _ (clip hu)) ?_ ?_ ?_ ?_
  · intro d j u hu hd
    exact ((weight_rate (pos hu)).differentiableAt.mul ((p.diff j (clip hu) hd).sub
      ((charge_rate α u).pow 2).differentiableAt)).sub (ceiling_rate τ (pos hu)).differentiableAt
  · intro d e j u hu hd he
    unfold z
    rw [p.same d e j u (clip hu) hd he]
  · exact fun _ j hu => sub_nonpos.mpr (p.initial_estimate small j hu)
  intro d j u hu hd hn mx
  have h₀ := clip hu
  obtain ⟨r,dr,er⟩ := p.step d j _ h₀ hd
  have le (k) : f d k u ≤ f d j u :=
    (sub_le_sub_iff_right _).mp (le_of_mul_le_mul_left ((sub_le_sub_iff_right _).mp
      (mx k)) (weight_pos u))
  have mu : mean (f d) u ≤ f d j u := by
    unfold mean
    linarith only [le false,le true]
  have hy : 0 ≤ f d j u := by
    have mx₀ := (ceiling_pos hp hu.1).trans_lt (sub_pos.mp hn)
    exact (sq_nonneg (charge α u)).trans (sub_pos.mp (pos_of_mul_pos_right mx₀
      (weight_pos u).le)).le
  have pay : 0 + τ^3*u ≤ 1/16 := by
    rw [zero_add]
    exact (mul_le_of_le_one_right (pow_pos hp 3).le h₀.2).trans (small_cube small)
  have band : f d j u ≤ 1/4 := by
    refine (p.peak j h₀ hd (by norm_num) pay).trans ?_
    obtain ⟨v,w⟩ := charge_range p.level h₀
    exact (pow_le_pow_left₀ (add_nonneg v (Real.sqrt_nonneg _))
      (add_le_add w (Real.sqrt_le_iff.mpr ⟨show (0:ℝ) ≤ 1/4 by norm_num,by norm_num⟩)) 2).trans
      (by norm_num)
  have src : forcing α u (mean (f d) u) ≤ 2*rate α u*Trigger.shape 0 (f d j u) := by
    unfold forcing
    rw [active (mu.trans band),active band]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mu) (rate_range p.level h₀).1
  have rem := (sub_le_sub_left src r).trans (abs_le.mp er).2
  have en := dissipation (pos hu) (charge_range p.level h₀).1 hy (scale_rate (pos hu) α) rem
  refine ⟨_,((weight_rate (pos hu)).mul (dr.sub ((charge_rate α u).pow 2))).sub
    (ceiling_rate τ (pos hu)),?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul]
  linarith only [en]

theorem precise (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    {w : ℝ} (h₀ : 0 ≤ w) (hl : w ≤ delay (charge α 1) (mean (f d) 1))
    (hu : delay (charge α 1) (mean (f d) 1) ≤ w+τ^2)
    (i : Bool) : |f c i s - Evolve.start (charge α s-w)| ≤ 3*τ^2/4 := by
  have e := mul_le_mul_of_nonneg_right (charge_range p.level hs).2 (sq_nonneg τ)
  have pay : 0+τ^3 ≤ 1/16 := by rw [zero_add]; exact small_cube small
  refine p.project_error pay hs hc hd h₀ hl hu ?_ i ?_
  · linarith only [e,cube_scale small.2,sq_nonneg τ]
  rcases le_total s (4*τ) with a|a
  · have k := pow_le_pow_left₀ small.1.le small.2 2
    linarith only [p.starting small i hs hc a,mul_le_mul_of_nonneg_right k (sq_nonneg τ),e]
  exact p.later small i hs hc a

end PairTrace

end Kasumi.ThermalShadow

end

#print axioms Kasumi.ThermalShadow.segment
#print axioms Kasumi.ThermalShadow.above_root
#print axioms Kasumi.ThermalShadow.below_root
#print axioms Kasumi.ThermalShadow.charge_rate
#print axioms Kasumi.ThermalShadow.charge_range
#print axioms Kasumi.ThermalShadow.rate_range
#print axioms Kasumi.ThermalShadow.increasing
#print axioms Kasumi.ThermalShadow.active
#print axioms Kasumi.ThermalShadow.PairTrace.diff
#print axioms Kasumi.ThermalShadow.PairTrace.mean_rate
#print axioms Kasumi.ThermalShadow.PairTrace.mean_same
#print axioms Kasumi.ThermalShadow.PairTrace.mean_diff
#print axioms Kasumi.ThermalShadow.PairTrace.spread
#print axioms Kasumi.ThermalShadow.PairTrace.offset_bound
#print axioms Kasumi.ThermalShadow.PairTrace.bottom
#print axioms Kasumi.ThermalShadow.PairTrace.peak
#print axioms Kasumi.ThermalShadow.PairTrace.active_band
#print axioms Kasumi.ThermalShadow.PairTrace.toward_final
#print axioms Kasumi.ThermalShadow.PairTrace.reverse_low
#print axioms Kasumi.ThermalShadow.PairTrace.forward_gain
#print axioms Kasumi.ThermalShadow.PairTrace.reverse_high
#print axioms Kasumi.ThermalShadow.PairTrace.project_error
#print axioms Kasumi.ThermalShadow.PairTrace.combined
#print axioms Kasumi.ThermalShadow.scale_charge
#print axioms Kasumi.ThermalShadow.scale_rate
#print axioms Kasumi.ThermalShadow.PairTrace.starting
#print axioms Kasumi.ThermalShadow.PairTrace.initial_estimate
#print axioms Kasumi.ThermalShadow.PairTrace.later
#print axioms Kasumi.ThermalShadow.PairTrace.precise
