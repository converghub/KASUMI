import ImpactSlopeBarrier
import ImpactResolution

/-! Recovery of an unknown gas law from a noisy, possibly ambiguous,
pressure measurement. The compatible exponent set splits into at most
two intervals. Interval endpoints may be excluded. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

structure Valley (o : Shot) (p : Fluid → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  shape : ∀ a b c, Fits o a → Fits o b → Fits o c → a.g.γ < b.g.γ → b.g.γ < c.g.γ →
    p b < max (p a) (p c)
  growth : ∀ a c, Fits o a → Fits o c → foot o p a c → K * (c.g.γ-a.g.γ)^2 ≤ p c - p a

def down (o : Shot) (p : Fluid → ℝ) (a : Fluid) :=
  ∀ b, Fits o b → b.g.γ ≤ a.g.γ → p a ≤ p b

def up (o : Shot) (p : Fluid → ℝ) (a : Fluid) :=
  ∀ b, Fits o b → a.g.γ ≤ b.g.γ → p a ≤ p b

variable {o : Shot} {p : Fluid → ℝ} {K : ℝ} {a b c : Fluid} (v : Valley o p K)

theorem signal_valley {L : Load} (hs : L.Z o.d < o.Z) :
    Valley o (signal o L) (softGain o L) :=
  ⟨gain_pos hs,fun _ _ _ ha hb hc hx hy => valley ha hb hc hx hy hs,
    fun _ _ ha hc => side_gain ha hc hs⟩

theorem down_foot (hc : down o p c) (h : a.g.γ ≤ c.g.γ) : foot o p c a := by
  intro b hb hi
  rw [uIcc_of_ge h] at hi
  exact hc b hb hi.2

theorem up_foot (ha : up o p a) (h : a.g.γ ≤ c.g.γ) : foot o p a c := by
  intro b hb hi
  rw [uIcc_of_le h] at hi
  exact ha b hb hi.1

include v

theorem split_side (hb : Fits o b) : down o p b ∨ up o p b := by
  by_contra! h
  unfold down up at h
  push_neg at h
  obtain ⟨⟨l,hl,h₁,lm⟩,⟨r,hr,h₂,rm⟩⟩ := h
  have h₃ := h₁.lt_of_ne (fun e => lm.ne (congrArg p (hl.unique hb e)))
  have h₄ := h₂.lt_of_ne (fun e => rm.ne (congrArg p (hb.unique hr e).symm))
  exact (v.shape l b r hl hb hr h₃ h₄).asymm (max_lt lm rm)

theorem down_closed (hb : Fits o b) (hc : Fits o c) (h : b.g.γ ≤ c.g.γ)
    (he : down o p c) : down o p b := by
  rcases h.eq_or_lt with e|e
  · rwa [hb.unique hc e]
  intro a ha h'
  rcases h'.eq_or_lt with k|k
  · rw [ha.unique hb k]
  exact ((lt_max_iff.mp (v.shape a b c ha hb hc k e)).resolve_right
    (not_lt.mpr (he b hb h))).le

theorem up_closed (ha : Fits o a) (hb : Fits o b) (h : a.g.γ ≤ b.g.γ)
    (he : up o p a) : up o p b := by
  rcases h.eq_or_lt with e|e
  · rwa [←ha.unique hb e]
  intro c hc h'
  rcases h'.eq_or_lt with k|k
  · rw [hb.unique hc k]
  exact ((lt_max_iff.mp (v.shape a b c ha hb hc e k)).resolve_left
    (not_lt.mpr (he b hb h))).le

def side (o : Shot) (p : Fluid → ℝ) (inc : Bool) (a : Fluid) :=
  if inc then up o p a else down o p a

def candidates (o : Shot) (p : Fluid → ℝ) (u e : ℝ) :=
  {g | ∃ a, Fits o a ∧ a.g.γ = g ∧ |p a-u| ≤ e}

def band (o : Shot) (p : Fluid → ℝ) (u e : ℝ) (inc : Bool) :=
  {g | ∃ a, Fits o a ∧ a.g.γ = g ∧ |p a-u| ≤ e ∧ side o p inc a}

variable {u e : ℝ} {inc : Bool}

theorem partition (u e : ℝ) :
    candidates o p u e = band o p u e false ∪ band o p u e true := by
  ext g
  constructor
  · rintro ⟨a,ha,rfl,he⟩
    rcases split_side v ha with h|h
    · exact Or.inl ⟨a,ha,rfl,he,h⟩
    exact Or.inr ⟨a,ha,rfl,he,h⟩
  rintro (⟨a,ha,rfl,he,_⟩|⟨a,ha,rfl,he,_⟩) <;> exact ⟨a,ha,rfl,he⟩

theorem interval (u e : ℝ) (inc : Bool) : OrdConnected (band o p u e inc) := by
  constructor
  rintro _ ⟨a,ha,rfl,he,sa⟩ _ ⟨c,hc,rfl,hf,sc⟩ t ht
  rcases ht.1.eq_or_lt with et|h₁
  · exact ⟨a,ha,et,he,sa⟩
  rcases ht.2.eq_or_lt with et|h₂
  · exact ⟨c,hc,et.symm,hf,sc⟩
  let b := o.material t (fills ha hc ⟨h₁,h₂⟩)
  have hb : Fits o b := Shot.fits _
  refine ⟨b,hb,rfl,?_⟩
  have upper : p b-u ≤ e := by
    have hi := v.shape a b c ha hb hc h₁ h₂
    rw [sub_le_iff_le_add]
    exact hi.le.trans (max_le (sub_le_iff_le_add.mp (abs_le.mp he).2)
      (sub_le_iff_le_add.mp (abs_le.mp hf).2))
  cases inc
  · have h : down o p c := sc
    exact ⟨abs_le.mpr ⟨(abs_le.mp hf).1.trans (sub_le_sub_right (h b hb ht.2) u),upper⟩,
      down_closed v hb hc ht.2 h⟩
  have h : up o p a := sa
  exact ⟨abs_le.mpr ⟨(abs_le.mp he).1.trans (sub_le_sub_right (h b hb ht.1) u),upper⟩,
    up_closed v ha hb ht.1 h⟩

theorem side_width (ha : Fits o a) (hc : Fits o c)
    (sa : side o p inc a) (sc : side o p inc c) :
    K * (c.g.γ-a.g.γ)^2 ≤ |p c-p a| := by
  have l : foot o p a c ∨ foot o p c a := by
    rcases le_total a.g.γ c.g.γ with he|he
    · cases inc
      · exact .inr (down_foot sc he)
      exact .inl (up_foot sa he)
    cases inc
    · exact .inl (down_foot sa he)
    exact .inr (up_foot sc he)
  rcases l with h|h
  · exact (v.growth a c ha hc h).trans (le_abs_self _)
  rw [←neg_sub a.g.γ c.g.γ,neg_sq,abs_sub_comm]
  exact (v.growth c a hc ha h).trans (le_abs_self _)

def spectralWidth (K e : ℝ) := Real.sqrt (2*e/K)

theorem band_width {x y : ℝ} (hx : x ∈ band o p u e inc) (hy : y ∈ band o p u e inc) :
    |y-x| ≤ spectralWidth K e ∧ |o.loss y-o.loss x| ≤ o.breadth (spectralWidth K e) := by
  obtain ⟨a,ha,rfl,he,sa⟩ := hx
  obtain ⟨c,hc,rfl,hf,sc⟩ := hy
  have k := side_width v ha hc sa sc
  have d : |p c - p a| ≤ 2 * e := by
    rw [abs_le] at he hf ⊢
    constructor <;> linarith only [he.1,he.2,hf.1,hf.2]
  have h : |c.g.γ-a.g.γ| ≤ spectralWidth K e := by
    unfold spectralWidth
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀ v.pos,mul_comm]
    exact k.trans d
  exact ⟨h,o.diameter ha.allowed hc.allowed h⟩

theorem exact_side (u : ℝ) (inc : Bool) : (band o p u 0 inc).Subsingleton := by
  intro x hx y hy
  have h := (band_width v hy hx).1
  simpa only [spectralWidth,mul_zero,zero_div,Real.sqrt_zero,abs_nonpos_iff,sub_eq_zero] using h

theorem no_third (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (he : p a = p b) (hf : p a = p c) :
    a = b ∨ a = c ∨ b = c := by
  have eq (x y : Fluid) (hx : Fits o x) (hy : Fits o y) (e : p x = p y)
      {j : Bool} (u : side o p j x) (w : side o p j y) : x = y := by
    have hm : x.g.γ ∈ band o p (p x) 0 j :=
      ⟨x,hx,rfl,by rw [sub_self,abs_zero],u⟩
    have hn : y.g.γ ∈ band o p (p x) 0 j :=
      ⟨y,hy,rfl,by rw [e,sub_self,abs_zero],w⟩
    exact hx.unique hy (exact_side v _ _ hm hn)
  have q := he.symm.trans hf
  rcases split_side v ha with sa|sa <;>
    rcases split_side v hb with sb|sb <;>
      rcases split_side v hc with sc|sc
  all_goals first
    | exact .inl (eq _ _ ha hb he (j := true) sa sb)
    | exact .inl (eq _ _ ha hb he (j := false) sa sb)
    | exact .inr (.inl (eq _ _ ha hc hf (j := true) sa sc))
    | exact .inr (.inl (eq _ _ ha hc hf (j := false) sa sc))
    | exact .inr (.inr (eq _ _ hb hc q (j := true) sb sc))
    | exact .inr (.inr (eq _ _ hb hc q (j := false) sb sc))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.signal_valley
#print axioms Kasumi.Impact.Echo.down_foot
#print axioms Kasumi.Impact.Echo.up_foot
#print axioms Kasumi.Impact.Echo.split_side
#print axioms Kasumi.Impact.Echo.down_closed
#print axioms Kasumi.Impact.Echo.up_closed
#print axioms Kasumi.Impact.Echo.partition
#print axioms Kasumi.Impact.Echo.interval
#print axioms Kasumi.Impact.Echo.side_width
#print axioms Kasumi.Impact.Echo.band_width
#print axioms Kasumi.Impact.Echo.exact_side
#print axioms Kasumi.Impact.Echo.no_third
