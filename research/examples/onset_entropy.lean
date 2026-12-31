import onset_base

/-! Total entropy production on the coupled eleven-species solution.
The gas uses log of its stored gamma-two entropy coordinate. With the
other ten specific entropies, the full current includes conductive heat
divided by temperature. Production is strictly positive in each open
cell and on the moving sheet. The final test inequality includes all
C¹ compactly supported tests on forward time. -/

noncomputable section
namespace Kasumi.Onset.Entropy
open General Coupled MeasureTheory Filter
open General.Axial Finset
open scoped Topology

/-- The gamma-two gas stores the positive parameter p / ρ² in its
entropy coordinate. The ten other species store specific entropy. -/
def specific (p : Active.Mixed) (i : Species) (c : Bool) (x : X) :=
  if i = gas then Real.log (p.entropy c i x) else p.entropy c i x

/-- The time coordinate is mass density times specific entropy. Each
spatial coordinate includes the contribution of conduction at T = e. -/
def component (p : Active.Mixed) (i : Species) (c : Bool) : Current :=
  fun k x => (p.field c i).mass k x * specific p i c x +
    Fin.cases 0 ((p.field c i).q x) k / (p.field c i).e x

def total (p : Active.Mixed) (c : Bool) : Current :=
  fun k x => ∑ i, component p i c k x

theorem advection (p : Active.Mixed) (i : Species) (c : Bool)
    (h : ∀ x j, (p.field c i).q x j = 0) :
    component p i c = fun k x => (p.field c i).mass k x * specific p i c x := by
  funext k x
  have hz : Fin.cases (motive := fun _ => ℝ) 0 ((p.field c i).q x) k = 0 := by
    cases k using Fin.cases with
    | zero => rfl
    | succ j => exact h x j
  rw [component,hz,zero_div,add_zero]

section Gas

variable (f : Shock.Profile) (s r v h : ℝ) (q : Shock.Strength)

def gasCurrent : Current := fun k x =>
  (Shock.field f s r v h).mass k x * Real.log (Shock.entropy f r h x)

theorem gas_smooth (hr : 0 < r) (hh : 0 < h) (k : Slot) :
    ContDiff ℝ 1 (gasCurrent f s r v h k) :=
  (Shock.mass_c1 f s r v h k).mul ((contDiff_const.mul (f.smooth.pow 4)).log
    (fun x => (mul_pos (div_pos hh hr) (pow_pos (f.pos x) _)).ne'))

theorem gas_balance (hr : 0 < r) (hh : 0 < h) (x : X) :
    divergence (gasCurrent f s r v h) x = 0 := by
  refine sum_eq_zero fun k _ => Coupled.Shear.unchanged
    ((gas_smooth f s r v h hr hh k).differentiable le_rfl x) ?_
  intro t
  cases k using Fin.cases with
  | zero => simp [gasCurrent,Bulk.Field.mass,Shock.field,Shock.entropy,Shock.stationary]
  | succ j =>
    simp only [gasCurrent,Bulk.Field.mass,Fin.cases_succ]
    fin_cases j <;> simp +decide [Shock.field,Shock.entropy,Shock.longitudinal]

theorem gas_normal (x : X) :
    normalFlux (gasCurrent f s r v h) x Shock.normal s =
      r*v/f.a x * Real.log (Shock.entropy f r h x) := by
  rw [← Shock.transport f s r v h x]
  simp +decide [normalFlux,gasCurrent,Fin.sum_univ_succ,Fin.sum_univ_three,
    Bulk.Field.mass,Shock.field,Shock.state,Shock.normal,Face.Trace.massFlux,Face.dot,traceAt]
  ring

def gasSide (c : Bool) := gasCurrent f s (Shock.densityScale q c)
  (Shock.velocityScale q c) (Shock.energyScale q c)

theorem gas_parameters (c : Bool) :
    0 < Shock.densityScale q c ∧ 0 < Shock.energyScale q c := by
  cases c
  · change 0 < (1 : ℝ) ∧ 0 < q.up
    rw [q.up_eq]
    norm_num
  · exact ⟨q.R_pos,q.down_pos⟩

theorem gas_surface (z : Vec) :
    let g := MovingGraph.geometry (Shock.plane s)
    let x := g.point z
    g.jump (gasSide f s q) z = q.Q / f.a x * Real.log (q.down/q.R / q.up) ∧
    0 < g.jump (gasSide f s q) z := by
  let g := MovingGraph.geometry (Shock.plane s)
  let x := g.point z
  have a : 0 < q.up := by rw [q.up_eq];norm_num
  have b := div_pos q.down_pos q.R_pos
  have t := pow_pos (f.pos x) 4
  have eq : g.jump (gasSide f s q) z = q.Q / f.a x * Real.log (q.down/q.R / q.up) := by
    rw [Geometry.jump,Shock.plane_speed,Shock.plane_normal]
    change normalFlux (gasCurrent f s q.R (q.Q / q.R) q.down) x Shock.normal s -
      normalFlux (gasCurrent f s 1 q.Q q.up) x Shock.normal s = _
    rw [gas_normal,gas_normal,mul_div_cancel₀ _ q.R_pos.ne',one_mul,← mul_sub]
    simp only [Shock.entropy,div_one,Real.log_mul b.ne' t.ne',Real.log_mul a.ne' t.ne',
      Real.log_div b.ne' a.ne',add_sub_add_right_eq_sub]
  refine ⟨eq,eq.symm ▸ ?_⟩
  exact mul_pos (div_pos q.Q_pos (f.pos x)) (Real.log_pos ((one_lt_div a).mpr
    (sub_pos.mp q.entropy_pos)))

end Gas

variable (q : Shock.Strength) (M Y Z b a δ : ℝ) (w : Scalar)

theorem gas_reduction :
    component (flow q M Y Z b a δ w) gas = gasSide (Shock.profile q Y Z) (M-q.Q) q := by
  funext c
  rw [advection]
  · funext k x
    rw [specific, if_pos rfl]
    rfl
  intro x j
  change (0:ℝ) + (if j = 0 then Slide.distance (M-q.Q) x *
    source weight receiver (seed q M Y Z b a) c gas x else 0) = 0
  simp [source,deposit,gas,receiver]

theorem gas_jump (z : Vec) :
    let p := flow q M Y Z b a δ w
    let x := p.geo.point z
    p.geo.jump (component p gas) z =
      q.Q / (Shock.profile q Y Z).a x * Real.log (q.down/q.R / q.up) ∧
    0 < p.geo.jump (component p gas) z := by
  dsimp only
  rw [gas_reduction]
  exact gas_surface (Shock.profile q Y Z) (M-q.Q) q z

def mixedTemp (i : Hidden.I) (x : X) := 1+(Hidden.slope b a i)^2*x 0 +
  Carrier.increment liquid solid w (.inr i) x

theorem mixed_energy (c : Bool) (i : Hidden.I) :
    ((flow q M Y Z b a δ w).field c (.inr i)).e = mixedTemp b a w i := by
  funext x
  change 1 + (Hidden.slope b a i)^2*x 0 + 0 + _ = _
  rw [add_zero]
  rfl

theorem mixed_specific (c : Bool) (i : Hidden.I) :
    specific (flow q M Y Z b a δ w) (.inr i) c = fun x => Real.log (mixedTemp b a w i x) := by
  funext x
  rw [specific,if_neg (by simp [gas])]
  by_cases h : (Sum.inr i : Species) = liquid ∨ .inr i = solid
  · change (if (Sum.inr i : Species) = liquid ∨ .inr i = solid then Real.log
      (((flow q M Y Z b a δ w).field c (.inr i)).e x) else _) = _
    rw [if_pos h,mixed_energy]
  push_neg at h
  rw [flow, Ignition.trial,(Carrier.unchanged _ _ _ _ h.1 h.2).2.1]
  change Real.log (1 + (Hidden.slope b a i)^2*x 0) = _
  simp [mixedTemp,Carrier.increment,h.1,h.2]

theorem mixed_stream (i : Hidden.I) (c : Bool) :
    component (flow q M Y Z b a δ w) (.inr i) c = fun k x =>
      Carrier.stream (Hidden.slope b a i) M k x * Real.log (mixedTemp b a w i x) := by
  rw [advection]
  · funext k x
    rw [mixed_specific,Bulk.Field.mass]
    change 1 * Carrier.stream (Hidden.slope b a i) M k x * _ = _
    rw [one_mul]
  intro x j
  change (0:ℝ) + (if j = 0 then Slide.distance (M-q.Q) x *
    source weight receiver (seed q M Y Z b a) c (.inr i) x else 0) = 0
  simp [source,deposit,receiver]

theorem mixed_jump (z : Vec) (i : Hidden.I) :
    let p := flow q M Y Z b a δ w
    p.geo.jump (component p (.inr i)) z = 0 := by
  simp only [Geometry.jump,mixed_stream,sub_self]

section Streaming

theorem stream_product (b M : ℝ) (f : Scalar) {x : X} (hf : DifferentiableAt ℝ f x) :
    divergence (fun k y => Carrier.stream b M k y * f y) x = Carrier.rate b M f x := by
  rw [← Carrier.stream_product]
  apply sum_congr rfl
  intro k _
  have t := (Carrier.stream_regular b M k).differentiable le_rfl x
  have h := (along t k).mul (along hf k)
  rw [(along (t.mul hf) k).unique h,Carrier.stream_flat,ray_zero,zero_mul,zero_add]

variable {q : Shock.Strength} {M Y Z b a δ : ℝ} {w : Scalar}

theorem temperature_smooth (b a : ℝ) (i : Hidden.I) (h : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (mixedTemp b a w i) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))).add
    (Carrier.increment_c1 liquid solid (.inr i) h)

theorem mixed_positive (a : ℝ) (i : Hidden.I) (h : Ignition.History b M q.Q δ w)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/4) {x : X} (ht : 0 ≤ x 0) : 0 < mixedTemp b a w i x := by
  obtain ⟨z,r⟩ := Ignition.dominant h hd ht
  have t := r.trans (Trigger.path_le b M q.Q hu x)
  refine add_pos_of_pos_of_nonneg (Ignition.base_pos ht) (add_nonneg ?_ ?_)
  · exact ite_nonneg z le_rfl
  exact ite_nonneg (by linarith only [t]) le_rfl

theorem mixed_regular (Y Z a : ℝ) (c : Bool) (i : Hidden.I)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) (k : Slot) :
    ContDiffAt ℝ 1 (component (flow q M Y Z b a δ w) (.inr i) c k) x := by
  rw [mixed_stream]
  exact (Carrier.stream_regular _ _ k).contDiffAt.mul
    ((temperature_smooth b a i h.smooth).contDiffAt.log (mixed_positive a i h hd hu ht).ne')

theorem mixed_balance (Y Z a : ℝ) (c : Bool) (i : Hidden.I)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) :
    divergence (component (flow q M Y Z b a δ w) (.inr i) c) x =
      ((Hidden.slope b a i)^2 + Carrier.supply liquid solid
        (Ignition.source b M q.Q δ w) (.inr i) x) / mixedTemp b a w i x := by
  have hp := mixed_positive a i h hd hu ht
  have t := (temperature_smooth b a i h.smooth).differentiable le_rfl x
  have r : ((background q M Y Z b a).field c (.inr i)).mass =
      Carrier.stream (Hidden.slope b a i) M := by
    funext k y
    rw [Bulk.Field.mass]
    change 1 * Carrier.stream (Hidden.slope b a i) M k y = _
    rw [one_mul]
  have s := Carrier.carry_rate (Onset.pair q M Y Z b a) c (.inr i) h.smooth x
  rw [r,Carrier.stream_product,show Carrier.rate b M w = _ from funext h.balance] at s
  rw [mixed_stream,stream_product _ _ _ (t.log hp.ne')]
  exact (Carrier.advect_log (Hidden.slope b a i) M
    (Carrier.increment_c1 liquid solid (.inr i) h.smooth) hp).trans
      (by rw [s];rfl)

end Streaming

section Exchange

def cross (q : Shock.Strength) (M b a δ : ℝ) (w : Scalar) (x : X) :=
  let j := Ignition.source b M q.Q δ w x
  j / mixedTemp b a w (0,true) x - j / mixedTemp b a w (3,true) x

def shear (b a : ℝ) (w : Scalar) (x : X) :=
  ∑ i, (Hidden.slope b a i)^2 / mixedTemp b a w i x

variable {q : Shock.Strength} {M Y Z b a δ : ℝ} {w : Scalar}

theorem cross_eq (a : ℝ) (h : Ignition.History b M q.Q δ w)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/4) {x : X} (ht : 0 ≤ x 0) :
    cross q M b a δ w x =
      Ignition.source b M q.Q δ w x * (1 - 2*w x) /
        (mixedTemp b a w (0,true) x * mixedTemp b a w (3,true) x) := by
  have t := (mixed_positive a (0,true) h hd hu ht).ne'
  have u := (mixed_positive a (3,true) h hd hu ht).ne'
  have d : mixedTemp b a w (3,true) x - mixedTemp b a w (0,true) x = 1 - 2*w x := by
    simp +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope]
    ring
  unfold cross
  rw [div_sub_div _ _ t u,← d]
  ring

theorem cross_nonnegative (a : ℝ) (h : Ignition.History b M q.Q δ w)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/4) {x : X} (ht : 0 ≤ x 0) :
    0 ≤ cross q M b a δ w x ∧
    (0 < cross q M b a δ w x ↔ 0 < Ignition.source b M q.Q δ w x) := by
  have hs := (Ignition.power_bound h hd hu ht).1
  have hw := (Ignition.dominant h hd ht).2.trans (Trigger.path_le b M q.Q hu x)
  have hp : 0 < 1 - 2*w x := by linarith only [hw]
  have ht₁ := mixed_positive a (0,true) h hd hu ht
  have ht₂ := mixed_positive a (3,true) h hd hu ht
  rw [cross_eq a h hd hu ht]
  exact ⟨div_nonneg (mul_nonneg hs hp.le) (mul_pos ht₁ ht₂).le,
    by rw [div_pos_iff_of_pos_right (mul_pos ht₁ ht₂),mul_pos_iff_of_pos_right hp]⟩

theorem shear_nonnegative (a : ℝ) (h : Ignition.History b M q.Q δ w)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/4) {x : X} (ht : 0 ≤ x 0) :
    0 ≤ shear b a w x :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (mixed_positive a i h hd hu ht).le

theorem mixed_sum (Y Z a : ℝ) (c : Bool) (h : Ignition.History b M q.Q δ w)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/4) {x : X} (ht : 0 ≤ x 0) :
    (∑ i : Hidden.I, divergence (component (flow q M Y Z b a δ w) (.inr i) c) x) =
      shear b a w x + cross q M b a δ w x := by
  simp only [mixed_balance Y Z a c _ h hd hu ht,add_div,sum_add_distrib,shear]
  congr 1
  simp [Carrier.supply,liquid,solid,sub_div,sum_sub_distrib,ite_div,cross]

end Exchange

def slider (i : Bool) : Species := .inl (.inr i)

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ} (δ : ℝ) (w : Scalar)

theorem slide_energy (b a : ℝ) (c i : Bool) :
    ContDiff ℝ 1 ((background q M Y Z b a).field c (slider i)).e :=
  (Slide.energy_c1 (M-q.Q) c i).add (PositiveSlide.smooth (M-q.Q) c)

theorem slide_eq (b a : ℝ) (c i : Bool) (k : Slot) {x : X}
    (h : 0 < ((background q M Y Z b a).field c (slider i)).e x) :
    component (flow q M Y Z b a δ w) (slider i) c k x =
      PositiveSlide.entropyCurrent ((background q M Y Z b a).field c (slider i)) k x := by
  rw [PositiveSlide.entropy_transport _ k x h,component,specific,
    if_neg (by simp [slider,gas])]
  unfold flow Ignition.trial
  have t := Carrier.unchanged (background q M Y Z b a) w (Ignition.source b M q.Q δ w) c
    (show slider i ≠ liquid by simp [slider,liquid])
    (show slider i ≠ solid by simp [slider,solid])
  rw [t.1,t.2.1]
  rfl

theorem slide_near (hb : 0 ≤ b) (ha : 0 ≤ a) (c i : Bool) (k : Slot)
    {x : X} (ht : 0 ≤ x 0) :
    component (flow q M Y Z b a δ w) (slider i) c k =ᶠ[𝓝 x]
      PositiveSlide.entropyCurrent ((background q M Y Z b a).field c (slider i)) k := by
  filter_upwards [(slide_energy q M Y Z b a c i).continuous.continuousAt.eventually
    (lt_mem_nhds (warm q M Y Z hb ha c (slider i) x ht))] with y hy
  exact slide_eq q M Y Z δ w b a c i k hy

theorem slide_regular (hb : 0 ≤ b) (ha : 0 ≤ a) (c i : Bool) (k : Slot)
    {x : X} (ht : 0 ≤ x 0) :
    ContDiffAt ℝ 1 (component (flow q M Y Z b a δ w) (slider i) c k) x := by
  have t := (solution q M Y Z hb ha).regular
  have e := (slide_energy q M Y Z b a c i).contDiffAt (x := x)
  have h := (warm q M Y Z hb ha c (slider i) x ht).ne'
  apply ContDiffAt.congr_of_eventuallyEq _ (slide_near q M Y Z δ w hb ha c i k ht)
  exact ((t.mass (slider i) c k).contDiffAt.mul ((e.log h).sub contDiffAt_const)).add
    ((t.thermal (slider i) c k).contDiffAt.div e h)

theorem slide_rate (hb : 0 ≤ b) (ha : 0 ≤ a) (c i : Bool)
    {x : X} (ht : 0 ≤ x 0) (hx : x ∈ (flow q M Y Z b a δ w).geo.cell c) :
    0 < divergence (component (flow q M Y Z b a δ w) (slider i) c) x := by
  have t : divergence (component (flow q M Y Z b a δ w) (slider i) c) x =
      divergence (PositiveSlide.entropyCurrent ((background q M Y Z b a).field c (slider i))) x := by
    apply sum_congr rfl
    intro k _
    rw [dx,dx,(slide_near q M Y Z δ w hb ha c i k ht).fderiv_eq]
  rw [t]
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  rw [(realize q M Y Z hb ha ψ hw).2]
  let u := 2*(Active.base q M Y Z).geo.window ψ*b^2
  let D := u + 2*(Active.base q M Y Z).geo.window ψ*a^2
  obtain ⟨_,p,r⟩ := PositiveSlide.production q M Y Z ψ D u weight
    (flat_const 1) (fun _ => one_pos) c i x ht hx
  exact p.trans_le r

theorem slide_jump (hb : 0 ≤ b) (ha : 0 ≤ a) (z : Vec) (i : Bool)
    (ht : 0 ≤ (flow q M Y Z b a δ w).geo.point z 0) :
    let p := flow q M Y Z b a δ w
    let x := p.geo.point z
    p.geo.jump (component p (slider i)) z = 1 / (2+x 0-(Slide.drift x)^2/2) ∧
    0 < p.geo.jump (component p (slider i)) z := by
  let g := background q M Y Z b a
  let y := (flow q M Y Z b a δ w).geo
  have t : y.jump (component (flow q M Y Z b a δ w) (slider i)) z =
      g.geo.jump (g.current (slider i) PositiveSlide.entropyCurrent) z := by
    have h (c : Bool) (k : Slot) := slide_eq q M Y Z δ w b a c i k
      (warm q M Y Z hb ha c (slider i) (y.point z) ht)
    simp only [Geometry.jump,normalFlux,h]
    rfl
  dsimp only
  rw [t]
  unfold g
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  rw [(realize q M Y Z hb ha ψ hw).2]
  exact PositiveSlide.surface_production _ _ _ _ _ _ _ _ z i ht

theorem group (f : Species → ℝ) :
    ∑ i, f i = f gas + (f (slider true) + f (slider false)) + ∑ i : Hidden.I, f (.inr i) := by
  simp [Fintype.sum_sum_type,Fintype.sum_bool,gas,slider]

theorem total_jump (p : Active.Mixed) (z : Vec) :
    p.geo.jump (total p) z = ∑ i, p.geo.jump (component p i) z := by
  simp only [Geometry.jump,normalFlux,total,mul_sum,sum_sub_distrib]
  exact congrArg₂ (· - ·) sum_comm sum_comm

section Surface

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ} (δ : ℝ) (w : Scalar)

theorem surface (hb : 0 ≤ b) (ha : 0 ≤ a) (z : Vec)
    (ht : 0 ≤ (flow q M Y Z b a δ w).geo.point z 0) :
    let p := flow q M Y Z b a δ w
    let x := p.geo.point z
    p.geo.jump (total p) z =
      q.Q / (Shock.profile q Y Z).a x * Real.log (q.down/q.R / q.up) +
      2 / (2+x 0-(Slide.drift x)^2/2) ∧ 0 < p.geo.jump (total p) z := by
  obtain ⟨r,t⟩ := gas_jump q M Y Z b a δ w z
  obtain ⟨f,g⟩ := slide_jump q M Y Z δ w hb ha z true ht
  obtain ⟨k,l⟩ := slide_jump q M Y Z δ w hb ha z false ht
  dsimp only
  have hz : (∑ i : Hidden.I, (flow q M Y Z b a δ w).geo.jump
      (component (flow q M Y Z b a δ w) (.inr i)) z) = 0 :=
    sum_eq_zero fun i _ => mixed_jump q M Y Z b a δ w z i
  rw [total_jump,group,hz,add_zero]
  refine ⟨?_,add_pos t (add_pos g l)⟩
  rw [r,f,k,← add_div,one_add_one_eq_two]

end Surface

section Bulk

variable {q : Shock.Strength} {M Y Z b a δ : ℝ} {w : Scalar}

theorem regular (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) (i : Species) (c : Bool) (k : Slot) :
    ContDiffAt ℝ 1 (component (flow q M Y Z b a δ w) i c k) x := by
  rcases i with (⟨⟩|i)|i
  · rw [show (Sum.inl (.inl ()) : Species) = gas from rfl,gas_reduction]
    obtain ⟨r,t⟩ := gas_parameters q c
    exact (gas_smooth _ _ _ _ _ r t k).contDiffAt
  · exact slide_regular q M Y Z δ w hb ha c i k ht
  exact mixed_regular Y Z a c i h hd hu ht k

theorem total_regular (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) (c : Bool) (k : Slot) :
    ContDiffAt ℝ 1 (total (flow q M Y Z b a δ w) c k) x :=
  ContDiffAt.sum fun i _ => regular Y Z hb ha h hd hu ht i c k

theorem total_rate (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) (c : Bool) :
    let p := flow q M Y Z b a δ w
    divergence (total p c) x = ∑ i, divergence (component p i c) x := by
  dsimp only
  unfold divergence
  rw [sum_comm (f := fun i k => dx k (component (flow q M Y Z b a δ w) i c k) x)]
  exact sum_congr rfl fun k _ => dx_sum (fun i => component (flow q M Y Z b a δ w) i c k)
    (fun i => (regular Y Z hb ha h hd hu ht i c k).differentiableAt le_rfl) k

theorem bulk (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) (c : Bool) (hx : x ∈ (flow q M Y Z b a δ w).geo.cell c) :
    let p := flow q M Y Z b a δ w
    divergence (total p c) x =
      (∑ i, divergence (component p (slider i) c) x) +
        (shear b a w x + cross q M b a δ w x) ∧
    0 < divergence (total p c) x := by
  have g : divergence (component (flow q M Y Z b a δ w) gas c) x = 0 := by
    rw [gas_reduction]
    obtain ⟨r,t⟩ := gas_parameters q c
    exact gas_balance _ _ _ _ _ r t x
  dsimp only
  rw [total_rate Y Z hb ha h hd hu ht c,group,g,zero_add,mixed_sum Y Z a c h hd hu ht,
    Fintype.sum_bool]
  exact ⟨rfl,add_pos_of_pos_of_nonneg (add_pos
    (slide_rate q M Y Z δ w hb ha c true ht hx)
    (slide_rate q M Y Z δ w hb ha c false ht hx))
      (add_nonneg (shear_nonnegative a h hd hu ht) (cross_nonnegative a h hd hu ht).1)⟩

end Bulk

section Local

/-! The logarithms can be singular before the initial slice. The
integration by parts argument only differentiates the current on the
closed support of a test. It requires no extension to negative time. -/

variable {φ f : Scalar} {zone : Set X}

theorem weighted_test (t : Test zone φ)
    (h : ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 f x) : Test zone (fun x => f x * φ x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),t.compact.mul_left,
    tsupport_mul_subset_right.trans t.interior⟩
  by_cases hx : x ∈ tsupport φ
  · exact (h x hx).mul t.smooth.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
  rw [hy,Pi.zero_apply,mul_zero]

theorem weighted_product (t : Test zone φ)
    (h : ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 f x) (k : Slot) (x : X) :
    dx k (fun y => f y * φ y) x = f x * dx k φ x + dx k f x * φ x := by
  by_cases hx : x ∈ tsupport φ
  · simp only [dx, fderiv_mul ((h x hx).differentiableAt le_rfl)
      (t.smooth.differentiable le_rfl x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have a := not_mem_tsupport_iff_eventuallyEq.mp hx
  have b : (fun y => f y * φ y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [a] with y hy
    rw [hy,Pi.zero_apply,mul_zero]
  simp [dx,a.eq_of_nhds,a.fderiv_eq,b.fderiv_eq,Pi.zero_def]

theorem weighted_integrable (t : Test zone φ)
    (h : ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 f x) (k : Slot) :
    Integrable (fun x => dx k f x * φ x) volume ∧
    Integrable (fun x => f x * dx k φ x) volume := by
  have u : Continuous (fun x => dx k f x * φ x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · have j := ((h x hx).fderiv_right (m := 0) (by norm_num)).continuousAt
      have v : ContinuousAt (dx k f) x :=
        (Continuous.continuousAt (f := fun L : X →L[ℝ] ℝ => L (basis k))
          (continuous_id.clm_apply continuous_const)).comp j
      exact v.mul t.smooth.continuous.continuousAt
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy,Pi.zero_apply,mul_zero]
  have i : Integrable (fun x => dx k f x * φ x) volume :=
    u.integrable_of_hasCompactSupport t.compact.mul_left
  have a := weighted_test t h
  have r : Integrable (dx k (fun y => f y * φ y)) volume :=
    (dx_cont a.smooth k).integrable_of_hasCompactSupport (a.compact.fderiv_apply ℝ (basis k))
  refine ⟨i,(r.sub i).congr ?_⟩
  filter_upwards with x
  simp only [Pi.sub_apply,weighted_product t h,add_sub_cancel_right]

end Local

section Form

variable {C E : Type*} [MeasurableSpace E] [Fintype C] {g : Geometry C E}
  {φ : Scalar} {J : C → Current}

/-- Every integrand is summable, even if the current itself cannot be
extended globally with one continuous derivative. -/
theorem local_form (v : Variation g) (t : Test g.zone φ)
    (h : ∀ c k x, x ∈ tsupport φ → ContDiffAt ℝ 1 (J c k) x) :
    g.action φ J = g.body φ (fun c => divergence (J c)) + g.sheet φ (g.jump J) ∧
    g.bulkOK φ (fun c => divergence (J c)) ∧ g.areaOK φ (g.jump J) ∧
    ∀ c k, Integrable (fun x => J c k x * dx k φ x) (volume.restrict (g.cell c)) := by
  have a (k : Slot) (c : C) := weighted_test t (h c k)
  have i (c : C) (k : Slot) := weighted_integrable t (h c k) k
  have j (c : C) (k : Slot) : Integrable (fun x => dx k (J c k) x * φ x)
      (volume.restrict (g.cell c)) := (i c k).1.restrict
  have d (k : Slot) := v.finite k _ (a k)
  have e : (fun y => g.jump J y * φ (g.point y)) =
      fun y => ∑ k, g.edge k (fun c x => J c k x * φ x) y := by
    funext y
    simp only [Geometry.jump,normalFlux,Geometry.edge,Geometry.covector,← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  have z : g.sheet φ (g.jump J) =
      ∑ k, ∫ y, g.edge k (fun c x => J c k x * φ x) y ∂g.surface := by
    rw [Geometry.sheet,e]
    exact integral_finset_sum _ (fun k _ => d k)
  refine ⟨?_,?_,?_,fun c k => (i c k).2.restrict⟩
  · have p (c : C) (k : Slot) :
        (∫ x in g.cell c, dx k (fun y => J c k y * φ y) x) =
          (∫ x in g.cell c, J c k x * dx k φ x) +
          ∫ x in g.cell c, dx k (J c k) x * φ x := by
      rw [← integral_add (i c k).2.restrict (j c k)]
      exact integral_congr_ae (Eventually.of_forall (weighted_product t (h c k) k))
    have b (c : C) : (∫ x in g.cell c, divergence (J c) x * φ x) =
        ∑ k, ∫ x in g.cell c, dx k (J c k) x * φ x := by
      simp only [divergence,sum_mul]
      exact integral_finset_sum _ (fun k _ => j c k)
    have r := sum_congr (s₁ := univ) rfl fun k _ => v.gauss k _ (a k)
    rw [sum_neg_distrib,← z,sum_comm] at r
    simp only [p,sum_add_distrib] at r
    simp only [Geometry.action,Geometry.body,b]
    linarith only [r]
  · intro c
    simp only [divergence,sum_mul]
    exact integrable_finset_sum _ fun k _ => j c k
  rw [Geometry.areaOK,e]
  exact integrable_finset_sum _ fun k _ => d k

end Form

section Sign

variable {C E : Type*} [MeasurableSpace E] [Fintype C] {g : Geometry C E}
  {φ : Scalar} {J : C → Current}

theorem strict_body (t : Test g.zone φ) (n : ∀ x, 0 ≤ φ x) (nz : φ ≠ 0)
    (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c)
    (cells : ∀ c, MeasurableSet (g.cell c))
    {f : C → Scalar} (hf : g.bulkOK φ f)
    (hp : ∀ c, ∀ x ∈ g.cell c, x ∈ tsupport φ → 0 < f c x) :
    0 < g.body φ f := by
  have u (c : C) : 0 ≤ᶠ[ae (volume.restrict (g.cell c))] fun x => f c x * φ x := by
    filter_upwards [ae_restrict_mem (cells c)] with x hx
    change 0 ≤ f c x * φ x
    by_cases h : φ x = 0
    · rw [h,mul_zero]
    exact mul_nonneg (hp c x hx (subset_tsupport φ h)).le (n x)
  have z (c : C) : 0 ≤ ∫ x in g.cell c, f c x * φ x := integral_nonneg_of_ae (u c)
  by_contra! hn
  have e : g.body φ f = 0 := le_antisymm hn (sum_nonneg fun c _ => z c)
  have a := (sum_eq_zero_iff_of_nonneg (fun c _ => z c)).mp e
  have r : ∀ᵐ x ∂volume, ∀ c, x ∈ g.cell c → f c x * φ x = 0 := by
    refine ae_all_iff.mpr fun c => (ae_restrict_iff' (cells c)).mp ?_
    exact (integral_eq_zero_iff_of_nonneg_ae (u c) (hf c)).mp (a c (mem_univ _))
  have h : φ =ᵐ[volume] 0 := by
    filter_upwards [cover,r] with x hx hy
    obtain ⟨c,hc⟩ := hx.exists
    by_contra hx
    exact (mul_ne_zero (hp c x hc (subset_tsupport φ hx)).ne' hx) (hy c hc)
  exact nz (Measure.eq_of_ae_eq h t.smooth.continuous continuous_const)

end Sign

section Distribution

variable {q : Shock.Strength} {M Y Z b a δ : ℝ} {w : Scalar}
variable {φ : Scalar}

theorem weak_balance (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    (t : Test Set.univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0) :
    let p := flow q M Y Z b a δ w
    p.geo.action φ (total p) =
      p.geo.body φ (fun c => divergence (total p c)) + p.geo.sheet φ (p.geo.jump (total p)) ∧
    p.geo.bulkOK φ (fun c => divergence (total p c)) ∧ p.geo.areaOK φ (p.geo.jump (total p)) ∧
    ∀ c k, Integrable (fun x => total p c k x * dx k φ x) (volume.restrict (p.geo.cell c)) :=
  local_form (solution q M Y Z hb ha).geometry t
    (fun c k x hx => total_regular Y Z hb ha h hd hu (ht x hx) c k)

theorem weak_positive (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    (t : Test Set.univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (n : ∀ x, 0 ≤ φ x) (nz : φ ≠ 0) :
    let p := flow q M Y Z b a δ w
    0 < p.geo.action φ (total p) := by
  let p := flow q M Y Z b a δ w
  have v := (solution q M Y Z hb ha).cover
  rw [zones,Measure.restrict_univ] at v
  obtain ⟨eq,ok,_⟩ := weak_balance Y Z hb ha h hd hu t ht
  dsimp only
  rw [eq]
  apply add_pos_of_pos_of_nonneg
  · exact strict_body t n nz v (measurable q M Y Z b a) ok
      (fun c x hx hs => (bulk Y Z hb ha h hd hu (ht x hs) c hx).2)
  apply integral_nonneg
  intro z
  change 0 ≤ p.geo.jump (total p) z * φ (p.geo.point z)
  by_cases hz : φ (p.geo.point z) = 0
  · rw [hz,mul_zero]
  exact mul_nonneg (surface q M Y Z δ w hb ha z (ht _ (subset_tsupport φ hz))).2.le (n _)

theorem weak_nonnegative (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    (t : Test Set.univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (n : ∀ x, 0 ≤ φ x) :
    let p := flow q M Y Z b a δ w
    0 ≤ p.geo.action φ (total p) := by
  by_cases nz : φ = 0
  · subst φ
    simp [Geometry.action,dx,Pi.zero_def]
  exact (weak_positive Y Z hb ha h hd hu t ht n nz).le

end Distribution


end Kasumi.Onset.Entropy

end

#print axioms Kasumi.Onset.Entropy.advection
#print axioms Kasumi.Onset.Entropy.gas_smooth
#print axioms Kasumi.Onset.Entropy.gas_balance
#print axioms Kasumi.Onset.Entropy.gas_normal
#print axioms Kasumi.Onset.Entropy.gas_parameters
#print axioms Kasumi.Onset.Entropy.gas_surface
#print axioms Kasumi.Onset.Entropy.gas_reduction
#print axioms Kasumi.Onset.Entropy.gas_jump
#print axioms Kasumi.Onset.Entropy.mixed_energy
#print axioms Kasumi.Onset.Entropy.mixed_specific
#print axioms Kasumi.Onset.Entropy.mixed_stream
#print axioms Kasumi.Onset.Entropy.mixed_jump
#print axioms Kasumi.Onset.Entropy.stream_product
#print axioms Kasumi.Onset.Entropy.temperature_smooth
#print axioms Kasumi.Onset.Entropy.mixed_positive
#print axioms Kasumi.Onset.Entropy.mixed_regular
#print axioms Kasumi.Onset.Entropy.mixed_balance
#print axioms Kasumi.Onset.Entropy.cross_eq
#print axioms Kasumi.Onset.Entropy.cross_nonnegative
#print axioms Kasumi.Onset.Entropy.shear_nonnegative
#print axioms Kasumi.Onset.Entropy.mixed_sum
#print axioms Kasumi.Onset.Entropy.slide_energy
#print axioms Kasumi.Onset.Entropy.slide_eq
#print axioms Kasumi.Onset.Entropy.slide_near
#print axioms Kasumi.Onset.Entropy.slide_regular
#print axioms Kasumi.Onset.Entropy.slide_rate
#print axioms Kasumi.Onset.Entropy.slide_jump
#print axioms Kasumi.Onset.Entropy.group
#print axioms Kasumi.Onset.Entropy.total_jump
#print axioms Kasumi.Onset.Entropy.surface
#print axioms Kasumi.Onset.Entropy.regular
#print axioms Kasumi.Onset.Entropy.total_regular
#print axioms Kasumi.Onset.Entropy.total_rate
#print axioms Kasumi.Onset.Entropy.bulk
#print axioms Kasumi.Onset.Entropy.weighted_test
#print axioms Kasumi.Onset.Entropy.weighted_product
#print axioms Kasumi.Onset.Entropy.weighted_integrable
#print axioms Kasumi.Onset.Entropy.local_form
#print axioms Kasumi.Onset.Entropy.strict_body
#print axioms Kasumi.Onset.Entropy.weak_balance
#print axioms Kasumi.Onset.Entropy.weak_positive
#print axioms Kasumi.Onset.Entropy.weak_nonnegative
