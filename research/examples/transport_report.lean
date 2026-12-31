import transport_signed
import transport_crease

/-! All finite numerical partitions, the zero-budget boundary and a rational yes/no test. -/
noncomputable section

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

variable {y : Flow D F I} {B : ℝ}

theorem exact_trace {C : Type*} [Finite C] {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ}
    {α s : ℝ} {c : C} (p : PairTrace A f α 0 0) (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (i : Bool) :
    f c i s = mean (f c) s ∧ f c i s ∈ Icc (0:ℝ) (charge α s ^ 2) := by
  have e := p.offset_bound i hs hc
  simp only [zero_mul,add_zero,abs_nonpos_iff,sub_eq_zero] at e
  refine ⟨e,by simpa only [zero_mul,add_zero,neg_zero] using p.bottom i hs hc,?_⟩
  let g := fun m => (charge α s + Real.sqrt m)^2
  have t : Continuous g := (continuous_const.add Real.continuous_sqrt).pow 2
  have h : Ioi (0:ℝ) ⊆ {m | f c i s ≤ g m} := fun m hm =>
    p.peak i hs hc hm (by simpa only [zero_mul,add_zero] using (show 0 < m from hm).le)
  have k : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; exact le_refl (0:ℝ)
  have v : f c i s ≤ g 0 := closure_minimal h (isClosed_le continuous_const t) k
  simpa [g] using v

theorem exchange_injective {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) (Trigger.amp b U Q x ^ 2))
    (hv : v ∈ Icc (0:ℝ) (Trigger.amp b U Q x ^ 2))
    (h : 2*Trigger.speed b U Q x * Trigger.shape 0 u =
         2*Trigger.speed b U Q x * Trigger.shape 0 v) : u=v := by
  by_cases a : Trigger.speed b U Q x = 0
  · have z : Trigger.amp b U Q x = 0 := by
      have r := (div_eq_zero_iff.mp a).resolve_right (by positivity)
      rw [Trigger.amp]
      rcases mul_eq_zero.mp r with y|y
      · rw [y,zero_mul,zero_div]
      rw [(mul_eq_zero.mp y).resolve_left two_ne_zero]
      norm_num
    rw [z,zero_pow (by decide)] at hu hv
    exact (hu.2.antisymm hu.1).trans (hv.1.antisymm hv.2)
  have m := mul_left_cancel₀ (mul_ne_zero two_ne_zero a) h
  have q := Trigger.amp_bounds b U Q x
  have z : Trigger.amp b U Q x ^ 2 ≤ 1/4 :=
    (pow_le_pow_left₀ q.1 q.2 2).trans (by norm_num)
  rw [active (hu.2.trans z),active (hv.2.trans z)] at m
  rw [← Real.sq_sqrt hu.1,m,Real.sq_sqrt hv.1]

theorem exact_intersection (a : Carrier.Pair g l h b U) (s : Solution g) (p : Partition g.geo)
    (k : Inputs g z l h b U Q 0 0 0) (initial : Initial z l h b U Q 0)
    (u : Free g y l h b U Q 0) (r : Together y z l h b U Q 0 R B) (hr : R ≤ 0 ∨ B ≤ 0)
    (hx : x ∈ Trigger.tube b U Q) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c)
    (hd : x ∈ region y.geo d) :
    (z.field c l).e x = (y.field d l).e x := by
  obtain ⟨j,t⟩ := r.1 c d x hx hc hd
  rcases hr with h|hB
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (((j _ (.inl rfl)).1).trans h))
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := p.global.symm ▸ subset_univ _
  have ht := signed_traces k a s hz le_rfl (by simp) initial hx
  rw [zero_add] at ht
  have v := exact_trace ht hx.1 (c:=c) (by change arc b U x (x 0) ∈ region (cut z.geo (Trigger.tube b U Q)) c; rwa [arc_here]) false
  simp only [Function.comp_apply,arc_here,mean,charge] at v
  have z₀ : progress b z l h c false x = mix b z l h c x := v.1
  have z₁ : mix b z l h c x ∈ Icc (0:ℝ) (Trigger.amp b U Q x ^ 2) := by
    rw [← z₀,amp_level]
    exact v.2
  rw [u.geometry] at hd
  have full := fill p s.cover
  have cp := consistent p s
  obtain ⟨el,_,e⟩ := two_values cp a s u full hd
  have tr := trace_along cp a s u full x
  have y₁ : part full b y l x ∈ Icc (0:ℝ) (Trigger.amp b U Q x ^ 2) := by
    simpa only [mem_Icc,Ignition.here,mul_zero,zero_mul,add_zero] using
      And.intro (Ignition.nonnegative tr hx.1.1) (Ignition.upper tr le_rfl hx.1.1)
  have same := sub_eq_zero.mp (abs_nonpos_iff.mp (t.trans hB))
  rw [exchange_mix,e,show Ignition.source b U Q 0 (part full b y l) x =
    input b U Q 0 (part full b y l) x from rfl,input_eq] at same
  have v₀ := z₀.trans (exchange_injective z₁ y₁ same)
  change (z.field c l).e x - Ignition.base b x = _ at v₀
  linarith only [v₀,el]

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

open General.Axial Onset

variable (q : Shock.Strength) (M Y Z : ℝ) {b a m R B ε ξ : ℝ}

theorem physical_class (hb : 0 ≤ b) (ha : 0 ≤ a) :
    ClassOf (background q M Y Z b a) liquid solid b M q.Q (Closed q M Y Z b a 0) :=
  ⟨fun _ r => r.rows,fun _ h => Onset.closed q M Y Z hb ha le_rfl (by norm_num) h⟩

/-- The numerical cell and face spaces are universally quantified.
There must be one physical solution on the original partition per trial. -/
def Uniform (b a : ℝ) (wall : Bool) (m R B : ℝ) :=
  ∀ {C E : Type} [Fintype C] [MeasurableSpace E], ∀ η ε ξ : ℝ,
    0 ≤ η → 0 ≤ ε → 0 ≤ ξ → η + (ε + ξ) ≤ m →
    ∀ z : Flow C E Species,
    Inputs (background q M Y Z b a) z liquid solid b M q.Q 0 ε ξ →
    Initial z liquid solid b M q.Q η →
    (wall = true → FixedWall z liquid solid b M q.Q) →
    Shadows (Closed q M Y Z b a 0) z liquid solid b M q.Q ξ R B

theorem nonzero (hb : 0 ≤ b) (ha : 0 ≤ a) (wall : Bool) (hm : 0 ≤ m)
    (k : Uniform q M Y Z b a wall m R B) : 0 < R ∧ 0 < B := by
  obtain ⟨z,j,w,h,t⟩ := ThermalCrease.liquid_obstruction q M Y Z hb ha
  have ini : Initial z liquid solid b M q.Q 0 := by
    intro c i x _ _ hx
    rw [h c i x hx,abs_zero]
  obtain ⟨y,g,r⟩ := k 0 0 0 le_rfl le_rfl le_rfl (by simpa using hm) z j ini (fun _ => w)
  by_contra! bad
  have v : R ≤ 0 ∨ B ≤ 0 := or_iff_not_imp_left.mpr fun n => bad (lt_of_not_ge n)
  exact t y g.rows (fun _ _ _ hx hc hd =>
    exact_intersection (pair q M Y Z b a) (Onset.solution q M Y Z hb ha)
      (partition q M Y Z b a) j ini g.rows r v hx hc hd)

theorem uniform_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (wall : Bool) (hm : m ∈ Icc (0:ℝ) (1/16)) :
    Uniform q M Y Z b a wall m R B ↔
      0 < R ∧ 0 < B ∧ tubeRadius m ≤ R ∧ powerRadius m ≤ B := by
  have v := pair q M Y Z b a
  have s := Onset.solution q M Y Z hb ha
  have p := partition q M Y Z b a
  have j := physical_class q M Y Z hb ha
  constructor
  · intro k
    obtain ⟨u,t⟩ := nonzero q M Y Z hb ha wall hm.1 k
    refine ⟨u,t,?_⟩
    rcases hm.1.eq_or_lt with h|h
    · simpa [← h,tubeRadius,powerRadius] using And.intro u.le t.le
    exact (budget_iff v s p j wall ⟨h,hm.2⟩).mp
      (fun η ε ξ hi he hj r z => k η ε ξ hi he hj r z)
  rintro ⟨u,t,hR,hB⟩ C E f g η ε ξ hi he hj r z k ini _
  rcases hm.1.eq_or_lt with h|h
  · have hi' : η = 0 := by linarith only [hi,he,hj,h,r]
    have he' : ε = 0 := by linarith only [hi,he,hj,h,r]
    have hj' : ξ = 0 := by linarith only [hi,he,hj,h,r]
    subst η ε ξ
    exact positive_tolerance v s p j k ini u t
  exact upper v s p j k hi (add_nonneg he hj) ini ⟨h,hm.2⟩ r hR hB

theorem exact_bounds (hb : 0 ≤ b) (ha : 0 ≤ a) (wall : Bool) (he : 0 ≤ ε) (hj : 0 ≤ ξ)
    (hr : ε+ξ ∈ Ioc (0:ℝ) (1/64)) :
    let F := FreshBudget wall (background q M Y Z b a) liquid solid b M q.Q
        (Closed q M Y Z b a 0) ε ξ
    F (3/4*(ε+ξ)^(2/3:ℝ)) (powerRadius (ε+ξ)) ∧
    ∀ R B, F R B → (ε+ξ)^(2/3:ℝ)/4 ≤ R := by
  have v := pair q M Y Z b a
  have s := Onset.solution q M Y Z hb ha
  have p := partition q M Y Z b a
  have j := physical_class q M Y Z hb ha
  exact ⟨fun _ k ini _ => fresh_upper v s p j k ini hr,fun _ _ => fresh_lower v s p j wall he hj hr⟩

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

theorem energy_check {m R : ℝ} :
    tubeRadius m ≤ R ↔ m ≤ R ∧ m ≤ 16*(R-m)^2 := by
  rw [tubeRadius,← le_sub_iff_add_le',div_le_iff₀ (by norm_num),Real.sqrt_le_iff]
  constructor
  · rintro ⟨v,t⟩
    exact ⟨by linarith only [v],by linarith only [t]⟩
  rintro ⟨v,t⟩
  exact ⟨by linarith only [v],by linarith only [t]⟩

theorem power_sq (m : ℝ) (hm : 0 ≤ m) : powerRadius m ^ 2 = 27*m/256 := by
  rw [powerRadius,mul_pow,Real.sq_sqrt hm,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem power_check {m B : ℝ} (hm : 0 ≤ m) (h : 0 ≤ B) :
    powerRadius m ≤ B ↔ 27*m ≤ 256*B^2 := by
  have z : 0 ≤ powerRadius m := by unfold powerRadius; positivity
  constructor
  · intro v
    linarith only [pow_le_pow_left₀ z v 2,power_sq m hm]
  intro v
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) h
  linarith only [v,power_sq m hm]

def allowed (m R B : ℚ) :=
  0 < R ∧ 0 < B ∧ m ≤ R ∧ m ≤ 16*(R-m)^2 ∧ 27*m ≤ 256*B^2

instance (m R B : ℚ) : Decidable (allowed m R B) := by unfold allowed; infer_instance

/-- A direct decision on the requested bounds, including zero. -/
def certify (m R B : ℚ) : Option Bool :=
  if 0 ≤ m ∧ m ≤ 1/16 then some (decide (allowed m R B)) else none

theorem outside (m R B : ℚ) : certify m R B = none ↔ ¬ (0 ≤ m ∧ m ≤ 1/16) := by
  simp [certify]

theorem allowed_real (m R B : ℚ) (hm : 0 ≤ m) :
    allowed m R B ↔ 0 < (R : ℝ) ∧ 0 < (B : ℝ) ∧
      tubeRadius m ≤ R ∧ powerRadius m ≤ B := by
  unfold allowed
  rw [energy_check]
  have h : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · rintro ⟨u,v,j,e,t⟩
    have a : 0 < (B:ℝ) := by exact_mod_cast v
    exact ⟨by exact_mod_cast u,a,⟨by exact_mod_cast j,by exact_mod_cast e⟩,
      (power_check h a.le).mpr (by exact_mod_cast t)⟩
  rintro ⟨u,v,⟨j,e⟩,t⟩
  have k := (power_check h v.le).mp t
  exact ⟨by exact_mod_cast u,by exact_mod_cast v,by exact_mod_cast j,
    by exact_mod_cast e,by exact_mod_cast k⟩

open General.Axial

theorem decide_shock (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (wall : Bool) {m : ℚ} (hm : 0 ≤ m ∧ m ≤ 1/16) (R B : ℚ) :
    (certify m R B = some true ↔ Uniform q M Y Z b a wall m R B) ∧
    (certify m R B = some false ↔ ¬Uniform q M Y Z b a wall m R B) := by
  have g : (m:ℝ) ∈ Icc (0:ℝ) (1/16) := ⟨by exact_mod_cast hm.1,by
    have u : (m:ℝ) ≤ ((1/16:ℚ):ℝ) := Rat.cast_le.mpr hm.2
    push_cast at u
    exact u⟩
  rw [uniform_iff q M Y Z hb ha wall g,← allowed_real m R B hm.1,certify,if_pos hm]
  simp

end Kasumi.ThermalShadow

end

#print axioms Kasumi.ThermalShadow.exact_trace
#print axioms Kasumi.ThermalShadow.exchange_injective
#print axioms Kasumi.ThermalShadow.exact_intersection
#print axioms Kasumi.ThermalShadow.physical_class
#print axioms Kasumi.ThermalShadow.nonzero
#print axioms Kasumi.ThermalShadow.uniform_iff
#print axioms Kasumi.ThermalShadow.exact_bounds
#print axioms Kasumi.ThermalShadow.energy_check
#print axioms Kasumi.ThermalShadow.power_sq
#print axioms Kasumi.ThermalShadow.power_check
#print axioms Kasumi.ThermalShadow.outside
#print axioms Kasumi.ThermalShadow.allowed_real
#print axioms Kasumi.ThermalShadow.decide_shock
