import reaction_modulus
import reaction_local
import reaction_map
import reaction_feedback
import reaction_contrast
import traction_perturb
import traction_range
import transmission_example
import transmission_position
import transmission_shear
import orbit_fields
import release_decision
import shear_joint
import bath_contrast
import bath_positive
import bath_enclose
import bath_certificate
import bath_lag_step

/-! The continuum equation is tested both at a fixed configuration and
on an initial time interval. A separate longitudinal weak formulation
continues through two transmissions. A second experiment releases a
compressed solid and follows the resulting rarefaction and gas shock. A slipping interface transmits a shear pulse driven by the
same contact pressure. A second shear law includes gas inertia and
thermal feedback. The separate finite grid has an inlet and
thermal coupling. Its error propagation starts with the original data. -/
noncomputable section
namespace Kasumi
open MeasureTheory
open scoped NNReal

namespace FreeBoundary.Motion
variable {m : Motion} {b : Body} {c t : ℝ} {r s : ℝ≥0} {a d : m.Acc b t}

theorem frozen_response (hp : Continuous (m.pos t)) (hi : m.stressFinite b c t)
    (ha : responds hp (scaleRigidity b r) c a) (hd : responds hp (scaleRigidity b s) c d)
    (hne : s ≠ r) (he : 0 < m.stored b t) :
    a ≠ d ∧
    (∀ U : Set Coupled.Vec, IsOpen U → (∀ᵐ x ∂b.shear, m.pos t x ∉ U) →
      ∀ᵐ y ∂m.current b t, y ∈ U → a y = d y) ∧
    ∀ q : ℝ≥0, ∃! z : m.Acc b t, responds hp (scaleRigidity b q) c z := by
  refine ⟨shear_changes_response hp ha hd hne he,
    fun _ hU hs => outside_solid hp (response_difference hp ha hd) hU hs,fun q => ?_⟩
  have hq := modulus_line hp hi ha hd hne q
  exact ⟨_,hq,fun _ hz => field_unique (b := scaleRigidity b q) hp
    (fun f => (hz.2 f).trans (hq.2 f).symm)⟩

end FreeBoundary.Motion

namespace FreeBoundary.Traction
open Coupled hiding elastic
open Set

/-- One nonempty observation class. Its exact signed range excludes the
initial interface condition of every smooth start for every load rate. -/
theorem sample_obstruction :
    (∃ u : Vec → Vec, ContDiff ℝ 1 u ∧ sample.Fits 0 u) ∧
    {s | attainable sample 0 s} = Icc (31/32) (41/32) ∧
    ∀ (u : Vec → Vec), ContDiff ℝ 1 u → sample.Fits 0 u →
      ∀ (m : Motion) (c T ε : ℝ), 0 < T → m.Balance threePhase c T ε →
        EqOn (m.pos 0) id threePhase.region → EqOn (m.vel 0) u threePhase.region →
          ¬ SmoothStart m threePhase := by
  refine ⟨sample_possible,sample_range,?_⟩
  intro u hu hr m c T ε hT h hi hv
  exact reading_excludes hu hr (by simp [threePhase]) (.inl rfl)
    (by rw [sample_values.2.2.1]; norm_num) hT h hi hv

end FreeBoundary.Traction

namespace Transmission
open Set

/-- The same pair of pressures throughout the two time slabs, including
the transmission event and the subsequent return to the waterline. -/
theorem verified_scattering :
    ∃! u : Run tank, WeakRun u ∧
      u.q ∈ Icc 4.8551719021032148977037287999784197 4.8551719021032148977037287999784198 ∧
      u.r ∈ Icc 4.88873965757150574957 4.88873965757150574958 ∧
      (∀ x, before u (crossing u) x = after u 0 x) ∧
      ∀ V : ℝ → ℝ,
        (∀ t ∈ Icc 0 (crossing u), Function.Injective (layered (before u t) V t)) ∧
        (∀ t ∈ Icc 0 (returning u),
          Function.Injective (layered (after u t) V (crossing u+t))) := by
  obtain ⟨u,h,_⟩ := solved tank
  exact ⟨u,⟨h,gas_water u,water_solid u,positions_meet u,fun V =>
    ⟨fun _ ht => layered_injective (injective_before u ht) V _,
     fun _ ht => layered_injective (injective_after u ht) V _⟩⟩,fun v _ => run_unique v u⟩

end Transmission

namespace Release
open Transmission Set

/-- The same initial data generate an ordered family of dissipative
responses. The strict Lax solver selects one first interaction. -/
theorem coupled_release :
    Scattering (contactP direct) (contactU direct) [back direct] [retreat direct] ∧
    (∀ p u l r, Scattering p u l r →
      p = contactP direct ∧ u = contactU direct ∧ l = [back direct] ∧ r = [retreat direct]) ∧
    StrictMono observe ∧
    ∀ b : Branch,
      Evolution (-1) (pattern b (-1)) ∧
      (∀ V F, weighted V F (pattern b edge) 0 = weighted V F (start edge) 0) ∧
      (∀ X, trajectory b 0 X = X + (x-1)*ramp X 0) ∧
      (∀ V, ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (layered (trajectory b t) V t)) ∧
      (∀ X, newPlace b 0 X = place gasState (pattern b edge) (hit b) X) ∧
      (∀ w z, ∀ s ∈ Icc 0 (1-hit b),
        (∫ τ in (0:ℝ)..hit b, rate w z (pattern b edge) τ) +
        (∫ τ in (0:ℝ)..s, rate w z (gasWaves b edge) τ + fanRate b edge w z τ) +
        (∫ τ in hit b..(hit b+s), rate w z (solidWaves b) τ) =
          afterPair b w z s - pairing w z (start edge) 0) ∧
      0 < thinHeat b ∧ |(-0.5289589847)-observe b| ≤ 0.0000090746 := by
  exact ⟨selected,fun _ _ _ _ => forced,observable,fun b =>
    ⟨evolution b le_rfl,common_trace b edge,same_initial_position b,
      fun V _ ht => no_collision b V ht,reconnect b,fun w z _ => transmitted_balance b w z,
      thin_positive b,prediction.1 b⟩⟩

end Release

namespace Antiplane
open Release Set

/-- Uniqueness is relative to a longitudinal branch and is asserted
on the physical slabs, including the two traces of the slip surface. -/
theorem coupled_shear (b : Branch) (f : ℝ → ℝ) (hc : ContDiff ℝ 1 f)
    (hl : Localized f) :
    let p := contactP b
    let s := wave p f
    Model p s ∧ Starts f s ∧ (∀ u, Model p u → Starts f u → Same u s) ∧
    (∀ t ∈ Icc (0:ℝ) 1, Function.Injective (position b s t) ∧
      ∀ X : Coupled.Vec, X 0 = edge → position b s t X 0 = surfaceAt b t) ∧
    (∃ z, Covers b z ∧ axialChange b z + totalStored s 1 - totalStored s 0 +
      totalHeat b s = axialSupply) := by
  obtain ⟨h,i,hu⟩ := determined (in_range b) hc hl
  obtain ⟨z,hz⟩ := covered b
  exact ⟨h,i,hu,fun _ ht => ⟨position_injective b _ ht,
    fun _ hx => moving_surface b _ ht hx⟩,z,hz,five_balance b h hz⟩

/-- A pulse is sampled once. The shock and the shear use the very same
branch. No comparison flow enters the radius in either estimate. -/
theorem coupled_sample (b : Branch) {N : ℕ} (hn : 0 < N) :
    let p := contactP b
    let s := wave p (interp N)
    let a := response p
    0 < thinHeat b ∧ 0 < resistance a 1 ∧ 0 < fluidHeat a 1 ∧
    0 < solidHeat a 1 ∧ 0 < friction p a 1 ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ X i, |position b s t X i - position b a t X i| ≤
      2*t*(1/(N:ℝ))^4) ∧
    |totalHeat b s - totalHeat b a| ≤ radius N 52 ∧
    (∀ z, Covers b z → axialChange b z + totalStored s 1 - totalStored s 0 +
      totalHeat b s = axialSupply) := by
  obtain ⟨h,a,c,d,e⟩ := heating_positive b
  obtain ⟨_,_,_,hb,he⟩ := sampled_solution b hn
  exact ⟨h,a,c,d,e,fun _ ht X i => position_error b hn ht X i,he,hb⟩

end Antiplane

namespace Bath
open Set Release Antiplane

/-- A single initial value problem in each longitudinal branch. Heat,
placement, shock vorticity and work all refer to the same solution. -/
theorem coupled_thermal (d : Branch) {β : ℝ} (hβ : β ∈ slab) :
    ∃ u, Experiment d β u ∧ (∀ v, Experiment d β v → Coincide u v) ∧
    (∀ t ∈ slab, mass u t = 8/15 ∧ temp d u t = losses d β u t ∧
      coeff d β u t = (1+β*losses d β u t)/32 ∧
      Function.Injective (placement d u t) ∧
      ∀ P : Coupled.Vec, P 0 = edge → placement d u t P 0 = surfaceAt d t) ∧
    StrictMonoOn (temp d u) slab ∧ CurlJump d u ∧
    deriv (sectionV u) (originX d) = probeCurl (waterV u (1/16)) (originX d) ∧
    (∃ z, Covers d z ∧ axialChange d z + storeE u 1 - 32/315 + losses d β u 1 = axialSupply) ∧
    0 < shockInput d 1 ∧ 0 < dragH u 1 ∧ 0 < fluidH (coeff d β u) u 1 ∧
    0 < solidH (coeff d β u) u 1 ∧ 0 < slipH (mix d) u 1 := by
  obtain ⟨u,h⟩ := response_exists (mix_range d) hβ (shockInput_cont d) (packet_fits _)
  obtain ⟨z,hz⟩ := Antiplane.covered d
  refine ⟨u,h,fun _ => response_unique (mix_range d) hβ (packet_fits _) h,?_,
    temp_grows hβ h,thermal_curl hβ h,measured_curl hβ h,
    ⟨z,hz,total_work h hz⟩,all_positive hβ h⟩
  intro t ht
  obtain ⟨hm,he⟩ := meter h ht
  exact ⟨hm,he,by rw [actual_rate hβ h ht,he],moving_layers d u ht⟩

theorem thermal_comparison (d : Branch) :
    ∃ u v, Experiment d 1 u ∧ Experiment d 0 v ∧ ¬Coincide u v ∧
      0 < 7*shockInput d (1/8)/16448 ∧
      (∀ e, WaterClose u v e → 7*shockInput d (1/8)/16448 ≤ e) ∧
      ∀ β ∈ Ioc (0:ℝ) 1, ∀ w, Experiment d β w →
        let X := originX d
        let J₁ := Transmission.J water (contactP d)
        let s := deriv (sectionV w) X
        let r := deriv (sectionV v) X
        s < r ∧ s/J₁ < r/J₁ := by
  obtain ⟨u,h,_⟩ := coupled_thermal d (β := 1) ⟨zero_le_one,le_rfl⟩
  obtain ⟨v,hv,_⟩ := coupled_thermal d (β := 0) ⟨le_rfl,zero_le_one⟩
  have hp := shockInput_pos d (show (0:ℝ) < 1/8 by norm_num)
  exact ⟨u,v,h,hv,distinct h hv,by positivity,fun _ => feedback_gap h hv,
    fun _ hβ _ hw => stronger_curl hβ hw hv⟩

end Bath

namespace Reaction.Coupling
open Grid
variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C] (a : Coupling I R C)
  {h : ℝ}

/-- Every positive compression is evaluated at the solved receiver
velocity. Tangential speeds are arbitrary. -/
def PortTrace (l : Law) (z : ℝ) :=
  ∀ b d : ℝ, ∀ hr : 0 < l.wind-z,
    let U := l.wind
    let D := U - mach (U-z)
    let f := upstream U b d
    let y := downstream U b d (U-z) hr.le
    NormalTrace.u normal y = z ∧ FrontHeat.Admissible pistonGas normal D f y ∧
    0 < FrontHeat.entropyFlux pistonGas normal D y - FrontHeat.entropyFlux pistonGas normal D f ∧
    l.shock z = l.area * FrontHeat.shock pistonGas normal D f y

theorem active_port (l : Law) (z : ℝ) : PortTrace l z := by
  intro b d hr
  dsimp only
  refine ⟨?_,piston_admissible _ _ _ hr.le,piston_entropy _ _ _ hr,(l.inlet_trace z b d hr.le).2.2⟩
  rw [receiver_speed]
  ring

theorem coupled_run (hh : 0 < h) (s : State I C) :
    ∃! p : ℕ → State I C, a.Path h s p ∧ ∀ n : ℕ,
      let u := p n
      let g := a.hot u.temp
      let w := g.midpoint hh u.x u.v
      a.E u ≤ a.E s + n*h*a.g.cap ∧
      (∀ c, s.temp c ≤ u.temp c) ∧
      a.E (p (n+1)) - a.E u + h*g.reversibleRate w = h*g.inputRate w ∧
      (∀ j, PortTrace (g.law j) (g.applyB w j)) ∧
      ∀ (z : I → ℝ) (e : ℝ), g.Covers h u.x u.v z e →
        ∀ j, (g.law j).Bracket (g.applyB w j) (g.applyB z j) ((∑ i, |g.B j i|)*e) := by
  obtain ⟨p,hp,hu⟩ := a.trajectory hh s
  refine ⟨p,⟨hp,fun n => ?_⟩,fun _ hf => hu _ hf.1⟩
  refine ⟨a.growth hh hp n,a.warming hh hp n,?_,fun _ => active_port _ _,
    fun _ _ he => Grid.enclosed _ hh he⟩
  rw [(a.advance_iff hh _ _).mp (hp.2 n)]
  exact a.energy_exact ((a.hot (p n).temp).midpoint_eq hh _ _)

end Reaction.Coupling
end Kasumi
end
#print axioms Kasumi.FreeBoundary.Motion.frozen_response
#print axioms Kasumi.FreeBoundary.Traction.sample_obstruction
#print axioms Kasumi.Transmission.verified_scattering
#print axioms Kasumi.Release.coupled_release
#print axioms Kasumi.Antiplane.coupled_shear
#print axioms Kasumi.Antiplane.coupled_sample
#print axioms Kasumi.Bath.coupled_thermal
#print axioms Kasumi.Bath.thermal_comparison
#print axioms Kasumi.Reaction.Coupling.active_port
#print axioms Kasumi.Reaction.Coupling.coupled_run
