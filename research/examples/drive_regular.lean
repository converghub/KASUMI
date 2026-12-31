import onset_base
import moving_error

/-! Joint first derivatives of the driven eleven-component state.

We differentiate both smooth extensions before selecting the moving cell.
The strength is never evaluated at the sonic transition. The active ignition
identity removes the clipped square root without differentiating across it. -/

noncomputable section
namespace Kasumi.Drive
open Coupled General

def wave (x : ℝ) : Shock.Strength := if h : 1 < x then ⟨x,h⟩ else ⟨2,by norm_num⟩

def field (M Y Z b a x : ℝ) :=
  Onset.flow (wave x) M Y Z b a (1/8) (Trigger.path b M (wave x).Q (1/8))

theorem wave_Q {x : ℝ} (h : 1 < x) : (wave x).Q = x := by
  rw [wave,dif_pos h]

namespace Regular
open General.Axial

variable {p : ℝ × X} (M Y Z b a : ℝ) (c : Bool)

/-- Each side is extended through the front before differentiating. -/
structure Material (p : ℝ × X) (f : ℝ → Bulk.Field) : Prop where
  density : ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).ρ z.2) p
  velocity : ∀ j, ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).v z.2 j) p
  energy : ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).e z.2) p
  pressure : ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).pressure z.2) p
  flux : ∀ j, ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).q z.2 j) p
  deformation : ∀ i j, ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).F z.2 i j) p
  stored : ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).W ((f z.1).F z.2)) p
  viscosity : ∀ i j, ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).τ z.2 i j) p
  elasticTerm : ∀ i j, ContDiffAt ℝ 1 (fun z : ℝ × X =>
    elastic (Bulk.gradient (f z.1).W ((f z.1).F z.2)) ((f z.1).F z.2) i j) p

theorem branch (r : Prop) [Decidable r] {f g : ℝ × X → ℝ}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    ContDiffAt ℝ 1 (fun z => if r then f z else g z) p := by
  by_cases h : r
  · simp only [if_pos h]
    exact hf
  · simp only [if_neg h]
    exact hg

namespace Material

theorem stress {f : ℝ → Bulk.Field} (h : Material p f) (i j : Axis) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (f z.1).stress z.2 i j) p :=
  ((branch (i = j) h.pressure.neg contDiffAt_const).add (h.viscosity i j)).add
    (h.density.mul (h.elasticTerm i j))

theorem addEnergy {f : ℝ → Bulk.Field} (h : Material p f) {d : ℝ → Scalar}
    (hd : ContDiffAt ℝ 1 (fun z : ℝ × X => d z.1 z.2) p) :
    Material p (fun x => Carrier.addE (d x) (f x)) :=
  ⟨h.density, h.velocity, h.energy.add hd, h.pressure, h.flux, h.deformation,
    h.stored, h.viscosity, h.elasticTerm⟩

end Material

theorem coordinate (p : ℝ × X) (i : Slot) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => z.2 i) p :=
  (contDiff_apply ℝ ℝ i).contDiffAt.comp p contDiffAt_snd

theorem strength (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (wave z.1).Q) p := by
  refine contDiffAt_fst.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with z hz using wave_Q hz

theorem distance (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Slide.distance (M - (wave z.1).Q) z.2) p :=
  (coordinate p 1).sub ((contDiffAt_const.sub (strength hp)).mul (coordinate p 0))

namespace Material

theorem adjusted {f : ℝ → Bulk.Field} (h : Material p f)
    {s : ℝ → ℝ} {F H : ℝ → Scalar}
    (hs : ContDiffAt ℝ 1 (fun z : ℝ × X => Slide.distance (s z.1) z.2) p)
    (hF : ContDiffAt ℝ 1 (fun z : ℝ × X => F z.1 z.2) p)
    (hH : ContDiffAt ℝ 1 (fun z : ℝ × X => H z.1 z.2) p) :
    Material p (fun x => adjust (s x) (F x) (H x) (f x)) := by
  refine ⟨h.density, h.velocity, h.energy, h.pressure, ?_, h.deformation, h.stored, ?_,
    h.elasticTerm⟩
  · exact fun j => (h.flux j).add (branch (j = 0) (hs.mul hH) contDiffAt_const)
  · exact fun i j => (h.viscosity i j).sub
      (branch (i = 0 ∧ j = 0) (hs.mul hF) contDiffAt_const)

end Material

theorem compressionRatio (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (wave z.1).R) p := by
  have hs := (strength hp).pow 2
  exact (contDiffAt_const.mul hs).div (hs.add contDiffAt_const) (by positivity)

theorem densityScale (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Shock.densityScale (wave z.1) c) p :=
  branch (c = true) (compressionRatio hp) contDiffAt_const

theorem velocityScale (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Shock.velocityScale (wave z.1) c) p :=
  branch (c = true) ((strength hp).div (compressionRatio hp) (wave p.1).R_pos.ne') (strength hp)

theorem energyScale (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Shock.energyScale (wave z.1) c) p := by
  have h := compressionRatio hp
  have hr := (wave p.1).R_pos
  have hq := (strength hp).pow 2
  exact branch (c = true)
    ((((contDiffAt_const.mul h).sub contDiffAt_const).mul hq).div
      (contDiffAt_const.mul (h.pow 2)) (by positivity))
    (((contDiffAt_const.sub h).mul hq).div (contDiffAt_const.mul h) (by positivity))

theorem transverse (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (Shock.profile (wave z.1) Y Z).a z.2) p := by
  have h := strength hp
  have hq := (wave p.1).Q_pos.ne'
  exact (((contDiffAt_const.div h hq).mul (coordinate p 2)).add
    ((contDiffAt_const.div h hq).mul (coordinate p 3))).exp

theorem gasMaterial (hp : 1 < p.1) :
    Material p (fun x => (Shock.sample (wave x) M Y Z).field c ()) := by
  have h := transverse Y Z hp
  have hr := densityScale c hp
  have he := energyScale c hp
  refine ⟨hr.div (h.pow 2) (pow_ne_zero _ ((Shock.profile (wave p.1) Y Z).pos p.2).ne'), ?_,
    he.mul (h.pow 2), hr.mul he, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact branch (j = 0) ((contDiffAt_const.sub (strength hp)).add
      ((velocityScale c hp).mul h)) contDiffAt_const
  · exact fun _ => contDiffAt_const
  · exact fun _ _ => contDiffAt_const
  · exact contDiffAt_const
  · exact fun _ _ => contDiffAt_const
  · exact fun i j => contDiffAt_const (c := elastic (Bulk.gradient (fun _ => 0) 0) 0 i j)

theorem gasEntropy (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (Shock.sample (wave z.1) M Y Z).entropy c () z.2) p := by
  have h : Shock.densityScale (wave p.1) c ≠ 0 := by
    cases c
    · exact one_ne_zero
    · exact (wave p.1).R_pos.ne'
  exact ((energyScale c hp).div (densityScale c hp) h).mul ((transverse Y Z hp).pow 4)

theorem slideMaterial (i : Bool) (hp : 1 < p.1) :
    Material p (fun x => Slide.field (M - (wave x).Q) c i) := by
  have hd := distance M hp
  have ht : ContDiffAt ℝ 1 (fun z : ℝ × X => Slide.drift z.2) p :=
    Slide.drift_c1.contDiffAt.comp p contDiffAt_snd
  refine ⟨contDiffAt_const, ?_, ?_, contDiffAt_const, fun _ => contDiffAt_const,
    fun _ _ => contDiffAt_const, contDiffAt_const, fun _ _ => contDiffAt_const,
    fun j l => contDiffAt_const (c := elastic (Bulk.gradient (fun _ => 0) 0) 0 j l)⟩
  · exact fun j => branch (j = 0) (contDiffAt_const.sub (strength hp))
      (branch (j = 1) ((hd.add contDiffAt_const).add (contDiffAt_const.mul ht)) contDiffAt_const)
  · exact ((contDiffAt_const.add (coordinate p 0)).sub ((ht.pow 2).div_const 2)).sub
      (contDiffAt_const.mul hd)

theorem shearMaterial (p : ℝ × X) (G k : ℝ) :
    Material p (fun _ => General.Shear.field G k M) := by
  have h (i j : Axis) : ContDiffAt ℝ 1
      (fun z : ℝ × X => (General.Shear.field G k M).F z.2 i j) p :=
    (General.Shear.deform_c1 G k M i j).contDiffAt.comp p contDiffAt_snd
  refine ⟨contDiffAt_const, ?_, ?_, contDiffAt_const, fun _ => contDiffAt_const, h,
    ?_, fun _ _ => contDiffAt_const, ?_⟩
  · exact fun j => (General.Shear.velocity_c1 G k M j).contDiffAt.comp p contDiffAt_snd
  · exact contDiffAt_const.add (contDiffAt_const.mul (coordinate p 0))
  · exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (h i j).mul (h i j))
  · intro i j
    simp only [General.Shear.field, Bulk.gradient_quadratic, elastic]
    exact ContDiffAt.sum fun l _ => (contDiffAt_const.mul (h i l)).mul (h j l)

theorem slideEnergy (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X =>
      PositiveSlide.addition (M - (wave z.1).Q) c i z.2) p := by
  have hd := distance M hp
  unfold PositiveSlide.addition
  split
  · exact contDiffAt_const.mul (hd.sub (Real.contDiff_arctan.contDiffAt.comp p hd))
  · exact contDiffAt_const

theorem gateWeight (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Trigger.beta b M (wave z.1).Q z.2) p := by
  have h (i : Axis) : ContDiffAt ℝ 1
      (fun z : ℝ × X => Trigger.label b M (wave z.1).Q z.2 i) p := by
    fin_cases i
    · exact ((coordinate p 1).sub ((contDiffAt_const.add (contDiffAt_const.mul
        (coordinate p 2))).mul (coordinate p 0))).add (strength hp)
    · exact coordinate p 2
    · exact coordinate p 3
  have hg (i : Axis) := Trigger.gate_c1.contDiffAt.comp p (h i)
  simp only [Trigger.beta, Fin.prod_univ_three]
  exact contDiffAt_const.mul (((hg 0).mul (hg 1)).mul (hg 2))

theorem amplitude (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Trigger.amp b M (wave z.1).Q z.2) p := by
  have ht := (coordinate p 0).pow 2
  exact ((gateWeight M b hp).mul ht).div (contDiffAt_const.add ht) (by positivity)

theorem ignitionRate (hp : 1 < p.1) (δ : ℝ) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Trigger.power b M (wave z.1).Q δ z.2) p := by
  have ht := coordinate p 0
  have hs : ContDiffAt ℝ 1 (fun z : ℝ × X => Trigger.speed b M (wave z.1).Q z.2) p :=
    ((gateWeight M b hp).mul (contDiffAt_const.mul ht)).div
      ((contDiffAt_const.add (ht.pow 2)).pow 2) (by positivity)
  exact (contDiffAt_const.mul hs).mul (contDiffAt_const.add (amplitude M b hp))

theorem ignitionEnergy (i : Species) (hp : 1 < p.1) (δ : ℝ) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Carrier.increment Onset.liquid Onset.solid
      (Trigger.path b M (wave z.1).Q δ) i z.2) p := by
  have h := amplitude M b hp
  have hw : ContDiffAt ℝ 1 (fun z : ℝ × X => Trigger.path b M (wave z.1).Q δ z.2) p :=
    (h.pow 2).add (contDiffAt_const.mul h)
  exact (branch (i = Onset.liquid) hw contDiffAt_const).add
    (branch (i = Onset.solid) (contDiffAt_const.sub hw) contDiffAt_const)

theorem ignitionSupply (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => Carrier.supply Onset.liquid Onset.solid
      (Ignition.source b M (wave z.1).Q (1/8)
        (Trigger.path b M (wave z.1).Q (1/8))) i z.2) p := by
  have h := ignitionRate M b hp (1/8)
  simp only [Ignition.active_source (δ := 1/8) b M _ (by norm_num) (by norm_num)]
  exact (branch (i = Onset.liquid) h contDiffAt_const).sub
    (branch (i = Onset.solid) h contDiffAt_const)

theorem seedMaterial (i : Species) (hp : 1 < p.1) :
    Material p (fun x => (Onset.seed (wave x) M Y Z b a).field c i) := by
  rcases i with ((_ | i) | i)
  · exact gasMaterial M Y Z c hp
  · exact slideMaterial M c i hp
  · exact shearMaterial M p (Hidden.modulus i.1) (Hidden.slope b a i)

theorem seedInput (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (Onset.seed (wave z.1) M Y Z b a).input c z.2 i) p := by
  rcases i with ((_ | i) | i)
  · exact contDiffAt_const (c := (0 : ℝ))
  · have ht : ContDiffAt ℝ 1 (fun z : ℝ × X => Slide.drift z.2) p :=
      Slide.drift_c1.contDiffAt.comp p contDiffAt_snd
    exact (contDiffAt_const.mul ht).mul ((distance M hp).add contDiffAt_const)
  · exact contDiffAt_const (c := (0 : ℝ))

theorem seedTransfer (i j : Species) (r : Axis) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X =>
      (Onset.seed (wave z.1) M Y Z b a).transfer c z.2 i j r) p := by
  rcases i with ((_ | i) | i) <;> rcases j with ((_ | j) | j) <;>
    try exact contDiffAt_const (c := (0 : ℝ))
  exact ((slideMaterial M c j hp).velocity r).sub ((slideMaterial M c i hp).velocity r)

theorem networkSpeed (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => speed (Onset.seed (wave z.1) M Y Z b a) c z.2 i) p :=
  (seedMaterial M Y Z b a c i hp).velocity 0

theorem networkLoad (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X =>
      load Onset.weight (Onset.seed (wave z.1) M Y Z b a) c i z.2) p := by
  have h := fun j => networkSpeed M Y Z b a c j hp
  exact ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (contDiffAt_const (c := (1 : ℝ))).mul ((h j).sub (h i))

theorem networkSource (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X =>
      source Onset.weight receiver (Onset.seed (wave z.1) M Y Z b a) c i z.2) p := by
  exact branch (i = receiver) (ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (networkSpeed M Y Z b a c j hp).mul (networkLoad M Y Z b a c j hp)).neg contDiffAt_const

theorem fullMaterial (i : Species) (hp : 1 < p.1) :
    Material p (fun x => (field M Y Z b a x).field c i) := by
  have h := (seedMaterial M Y Z b a c i hp).adjusted
    (s := fun x => M - (wave x).Q)
    (F := fun x => load Onset.weight (Onset.seed (wave x) M Y Z b a) c i)
    (H := fun x => source Onset.weight receiver (Onset.seed (wave x) M Y Z b a) c i)
    (distance M hp) (networkLoad M Y Z b a c i hp) (networkSource M Y Z b a c i hp)
  have hw := h.addEnergy (d := fun x => PositiveSlide.addition (M - (wave x).Q) c i)
    (slideEnergy M c i hp)
  exact hw.addEnergy (d := fun x =>
    Carrier.increment Onset.liquid Onset.solid (Trigger.path b M (wave x).Q (1/8)) i)
    (ignitionEnergy M b i hp (1/8))

theorem fullInput (i : Species) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (field M Y Z b a z.1).input c z.2 i) p :=
  ((seedInput M Y Z b a c i hp).add (((networkSpeed M Y Z b a c i hp).mul
    (networkLoad M Y Z b a c i hp)).add (networkSource M Y Z b a c i hp))).add
      (ignitionSupply M b i hp)

theorem fullTransfer (i j : Species) (r : Axis) (hp : 1 < p.1) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (field M Y Z b a z.1).transfer c z.2 i j r) p := by
  have h := fun k => networkSpeed M Y Z b a c k hp
  exact (seedTransfer M Y Z b a c i j r hp).add
    (branch (r = 0) ((contDiffAt_const (c := (1 : ℝ))).mul ((h j).sub (h i))) contDiffAt_const)

theorem caloric (i : Species) (hi : i ≠ gas) (x : ℝ) (z : X) :
    (field M Y Z b a x).entropy c i z = Real.log (((field M Y Z b a x).field c i).e z) := by
  let g := Onset.background (wave x) M Y Z b a
  let w := Trigger.path b M (wave x).Q (1/8)
  change (if i = Onset.liquid ∨ i = Onset.solid then
    Real.log ((g.field c i).e z + Carrier.increment Onset.liquid Onset.solid w i z)
    else g.entropy c i z) = Real.log ((g.field c i).e z +
      Carrier.increment Onset.liquid Onset.solid w i z)
  split
  · rfl
  · next ht =>
    rw [Carrier.increment, if_neg (not_or.mp ht).1, if_neg (not_or.mp ht).2, add_zero, add_zero]
    rcases i with ((_ | i) | i)
    · exact (hi rfl).elim
    · rfl
    · change Real.log (_ : ℝ) = Real.log (_ + (0 : ℝ))
      rw [add_zero]
      rfl

variable {b a}
theorem fullEntropy (hb : 0 ≤ b) (ha : 0 ≤ a) (i : Species)
    (hp : 1 < p.1) (ht : 0 ≤ p.2 0) :
    ContDiffAt ℝ 1 (fun z : ℝ × X => (field M Y Z b a z.1).entropy c i z.2) p := by
  by_cases hi : i = gas
  · subst i
    exact gasEntropy M Y Z c hp
  simp only [caloric M Y Z b a c i hi]
  have h : 0 < ((field M Y Z b a p.1).field c i).e p.2 :=
    Onset.positive (wave p.1) M Y Z hb ha
      (Ignition.active b M (wave p.1).Q (δ := 1/8) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) c i p.2 ht
  exact (fullMaterial M Y Z b a c i hp).energy.log h.ne'

/-- Joint differentiability includes the constitutive and graph-reaction
entries of every constituent, with no restriction on the chosen side. -/
theorem bulkC1 (hb : 0 ≤ b) (ha : 0 ≤ a) (hp : 1 < p.1) (ht : 0 ≤ p.2 0) :
    ContDiffAt ℝ 1 (fun z : ℝ × X =>
      Validation.Moving.bulk (field M Y Z b a z.1) c z.2) p := by
  apply contDiffAt_pi.mpr
  intro i
  have h := fullMaterial M Y Z b a c i hp
  refine h.density.prodMk ?_
  refine (contDiffAt_pi.mpr h.velocity).prodMk ?_
  refine h.energy.prodMk (h.pressure.prodMk ?_)
  refine (contDiffAt_pi.mpr h.flux).prodMk ?_
  refine (contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr (h.deformation j)).prodMk ?_
  refine h.stored.prodMk ?_
  refine (contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr (h.viscosity j)).prodMk ?_
  refine (contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr (h.stress j)).prodMk ?_
  refine (fullInput M Y Z b a c i hp).prodMk ?_
  refine (fullEntropy M Y Z c hb ha i hp ht).prodMk ?_
  exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun r => fullTransfer M Y Z b a c i j r hp

end Regular
end Kasumi.Drive
end

#print axioms Kasumi.Drive.wave_Q
#print axioms Kasumi.Drive.Regular.branch
#print axioms Kasumi.Drive.Regular.Material.stress
#print axioms Kasumi.Drive.Regular.Material.addEnergy
#print axioms Kasumi.Drive.Regular.coordinate
#print axioms Kasumi.Drive.Regular.strength
#print axioms Kasumi.Drive.Regular.distance
#print axioms Kasumi.Drive.Regular.Material.adjusted
#print axioms Kasumi.Drive.Regular.compressionRatio
#print axioms Kasumi.Drive.Regular.densityScale
#print axioms Kasumi.Drive.Regular.velocityScale
#print axioms Kasumi.Drive.Regular.energyScale
#print axioms Kasumi.Drive.Regular.transverse
#print axioms Kasumi.Drive.Regular.gasMaterial
#print axioms Kasumi.Drive.Regular.gasEntropy
#print axioms Kasumi.Drive.Regular.slideMaterial
#print axioms Kasumi.Drive.Regular.shearMaterial
#print axioms Kasumi.Drive.Regular.slideEnergy
#print axioms Kasumi.Drive.Regular.gateWeight
#print axioms Kasumi.Drive.Regular.amplitude
#print axioms Kasumi.Drive.Regular.ignitionRate
#print axioms Kasumi.Drive.Regular.ignitionEnergy
#print axioms Kasumi.Drive.Regular.ignitionSupply
#print axioms Kasumi.Drive.Regular.seedMaterial
#print axioms Kasumi.Drive.Regular.seedInput
#print axioms Kasumi.Drive.Regular.seedTransfer
#print axioms Kasumi.Drive.Regular.networkSpeed
#print axioms Kasumi.Drive.Regular.networkLoad
#print axioms Kasumi.Drive.Regular.networkSource
#print axioms Kasumi.Drive.Regular.fullMaterial
#print axioms Kasumi.Drive.Regular.fullInput
#print axioms Kasumi.Drive.Regular.fullTransfer
#print axioms Kasumi.Drive.Regular.caloric
#print axioms Kasumi.Drive.Regular.fullEntropy
#print axioms Kasumi.Drive.Regular.bulkC1
