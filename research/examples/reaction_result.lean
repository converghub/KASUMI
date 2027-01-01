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
import bath_work_step
import bath_selection
import bath_return
import bath_reverse
import bath_guarantee
import bath_window
import echo_defect
import echo_gain
import echo_place
import echo_displacement
import echo_ledger
import echo_capture
import echo_curl
import echo_local

/-! The continuum equation is tested both at a fixed configuration and
on an initial time interval. A separate longitudinal weak formulation
continues through two transmissions. A second experiment releases a
compressed solid and follows the resulting rarefaction and gas shock. A slipping interface transmits a shear pulse driven by the
same contact pressure. A second shear law includes gas inertia and
thermal feedback. A relative normal mode extracts mechanical work from the same reservoir. A second column ties the return wave to a moving shock and an internal generator. The separate finite grid has an inlet and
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

/-- The base release is selected once. Both faces, all five production
terms, the reservoir and the spatial vorticity use the same trajectory. -/
theorem coupled_piston (d : Branch) {β : ℝ} (hβ : β ∈ slab) :
    ∃ q u, Piston d β q u ∧
    (∀ p v, Piston d β p v → EqOn q p slab ∧ Coincide u v) ∧
    (∀ t ∈ slab, Function.Injective (advanced d u (shift q t) t) ∧
      axis d (shift q t) t edge = surfaceAt d t - shift q t ∧
      axis d (shift q t) t 0 = contactU d*t + shift q t ∧
      mass u t = 8/15 ∧
      remaining d q u t + kinetic q t = shockInput d t + dragH u t +
        fluidH (relaxation d β q u) u t + solidH (relaxation d β q u) u t + slipH (mix d) u t ∧
      (∫ s in (0:ℝ)..t, 2 * pressureInc d q u s * q s) = kinetic q t) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (shift q) (q t) t ∧
      HasDerivAt q (2 * pressureInc d q u t) t ∧ 0 < pressureInc d q u t ∧ 0 < q t ∧
      0 < shift q t) ∧
    ShiftedCurl d u (shift q (1/16)) ∧
    deriv (sectionV u) (originX d) = probeCurl (waterV u (1/16)) (originX d) ∧
    (∃ z, Covers d z ∧ axialChange d z + storeE u 1 - 32/315 + kinetic q 1 +
      (shockInput d 1 + dragH u 1 + fluidH (relaxation d β q u) u 1 +
        solidH (relaxation d β q u) u 1 + slipH (mix d) u 1 -
        (∫ s in (0:ℝ)..1, 2 * pressureInc d q u s * q s)) = axialSupply) ∧
    0 < shockInput d 1 ∧ 0 < dragH u 1 ∧ 0 < fluidH (relaxation d β q u) u 1 ∧
    0 < solidH (relaxation d β q u) u 1 ∧ 0 < slipH (mix d) u 1 := by
  obtain ⟨q,u,h⟩ := cycle_exists (mix_range d) hβ (shockInput_cont d) (packet_fits _)
  have hs (t : ℝ) (ht : t ∈ slab) : 0 ≤ shift q t :=
    intervalIntegral.integral_nonneg ht.1 (fun _ hx => (cycle_range h ⟨hx.1,hx.2.trans ht.2⟩).1)
  obtain ⟨z,hz⟩ := Antiplane.covered d
  refine ⟨q,u,h,fun _ _ => cycle_unique (mix_range d) hβ (shockInput_cont d) (packet_fits _) h,
    ?_,fun _ ht => pressure_motion hβ h ht,shifted_curl hβ h.rays (hs _ (by norm_num [slab])),
    measured_curl hβ h.rays,⟨z,hz,piston_energy hβ h hz⟩,all_positive hβ h.rays⟩
  intro t ht
  obtain ⟨hi,hf,hc⟩ := advanced_motion d u (hs t ht) ht
  rw [contact_trace d ht] at hc
  obtain ⟨hm,he⟩ := piston_meter h ht
  exact ⟨hi,hf,hc,hm,he,pressure_work hβ h ht⟩

theorem piston_comparison (d : Branch) {β : ℝ} (hb : β ∈ Ioc (0:ℝ) 1) :
    ∃ q u v, Piston d β q u ∧ Experiment d β v ∧
    (∀ t ∈ slab, coeff d β v t - relaxation d β q u t ∈
      Icc (β * kinetic q t/128) (7*β * kinetic q t/128)) ∧
    (0 < kinetic q 1 ∧ Near u v (kinetic q 1 / 8)) ∧
    ShiftedCurl d u (shift q (1/16)) ∧ CurlJump d v ∧
    ∀ H : ℝ, 0 < H →
      let a := shift q (1/16)
      let r := deriv (sectionV v) (originX d)
      let s := deriv (sectionV u) (originX d)
      0 < (-s)*4*a/(H*(H+4*a)) ∧
        (-s)*4*a/(H*(H+4*a)) < s/(H+4*a) - r/H ∧ s/(H+4*a) < 0 := by
  have hβ : β ∈ slab := ⟨hb.1.le,hb.2⟩
  obtain ⟨q,u,h,_,_,_,hc,_⟩ := coupled_piston d hβ
  obtain ⟨v,k,_,_,_,hv,_⟩ := coupled_thermal d hβ
  exact ⟨q,u,v,h,k,fun _ ht => rate_drop hβ h k ht,work_feedback hβ h k,hc,hv,
    fun _ hH => spatial_curl_drop hb h k hH⟩

/-- The pressure closure cannot select between distinct, dissipative
normal release branches. The observation time lies in the unit slab. -/
theorem piston_ambiguity {β : ℝ} (hβ : β ∈ slab) :
    let D := contactU Release.direct - contactU low
    let t := min 1 (8*D)
    ∃ q u p v, Piston low β q u ∧ Piston Release.direct β p v ∧
      (∀ d : Branch, ∀ V F, Transmission.weighted V F (pattern d edge) 0 =
        Transmission.weighted V F (start edge) 0) ∧
      (∀ X, axis low (shift q 0) 0 X = axis Release.direct (shift p 0) 0 X) ∧
      (∀ i, ∀ x ∈ slab, u i 0 x = v i 0 x) ∧ q 0 = 0 ∧ p 0 = 0 ∧
      0 < t ∧ ∀ y : ℝ, 0 < D*t/4 ∧ D*t/4 ≤
        max |y-axis Release.direct (shift p t) t 0| |y-axis low (shift q t) t 0| := by
  obtain ⟨q,u,h,_⟩ := coupled_piston low hβ
  obtain ⟨p,v,k,_⟩ := coupled_piston Release.direct hβ
  have hd : low < Release.direct := show (0.6:ℝ) < 0.68 by norm_num
  have hp := sub_pos.mpr (velocity_strict hd)
  have ht : 0 < min 1 (8*(contactU Release.direct - contactU low)) := lt_min one_pos (by positivity)
  refine ⟨q,u,p,v,h,k,fun d => common_trace d edge,?_,?_,?_,?_,ht,
    contact_uncertainty hβ h k ⟨ht,le_rfl⟩⟩
  · intro X
    simp only [axis,shift,intervalIntegral.integral_same,same_initial_position]
  · intro i x hx
    rw [h.rays.initial i x hx,k.rays.initial i x hx]
  · rw [piston_push hβ h ⟨le_rfl,zero_le_one⟩]; simp
  · rw [piston_push hβ k ⟨le_rfl,zero_le_one⟩]; simp

/-- The same two initial traces lead to opposite terminal orderings with and
without normal work. No common prediction or reading within the indicated
radius can cover both outputs when normal work is active, even with different gains. -/
theorem reversed_observation {y β γ : ℝ} (hy : y ∈ Icc 0.6 0.601) (hβ : β ∈ slab) (hγ : γ ∈ slab) :
    ∃ q u p v, Piston Release.direct β q u ∧ Piston (split y hy) γ p v ∧
      (∀ d : Branch, ∀ V F, Transmission.weighted V F (pattern d edge) 0 =
        Transmission.weighted V F (start edge) 0) ∧
      (∀ X, axis Release.direct (shift q 0) 0 X = axis (split y hy) (shift p 0) 0 X) ∧
      (∀ i, ∀ x ∈ slab, u i 0 x = v i 0 x) ∧ q 0 = 0 ∧ p 0 = 0 ∧
      0.000014 < surfaceAt Release.direct 1 - surfaceAt (split y hy) 1 ∧
      0.000028 < axis (split y hy) (shift p 1) 1 edge - axis Release.direct (shift q 1) 1 edge ∧
      ∀ z : ℝ, 0.000014 <
        max |z-axis (split y hy) (shift p 1) 1 edge| |z-axis Release.direct (shift q 1) 1 edge| := by
  obtain ⟨q,u,h,_⟩ := coupled_piston Release.direct hβ
  obtain ⟨p,v,k,_⟩ := coupled_piston (split y hy) hγ
  obtain ⟨hb,ha⟩ := surface_reversal hy hβ hγ h k
  refine ⟨q,u,p,v,h,k,fun d => common_trace d edge,?_,?_,?_,?_,hb,ha,fun z => ?_⟩
  · intro X
    simp only [axis,shift,intervalIntegral.integral_same,same_initial_position]
  · intro i x hx
    rw [h.rays.initial i x hx,k.rays.initial i x hx]
  · rw [piston_push hβ h ⟨le_rfl,zero_le_one⟩]; simp
  · rw [piston_push hγ k ⟨le_rfl,zero_le_one⟩]; simp
  · exact lt_of_lt_of_le (by linarith only [ha]) (two_values z)

end Bath

namespace Echo
open Bath Antiplane Set

/-- The same history closes the mechanical drive, the moving shock,
the water curl and all five heat sources. Uniqueness is for the
characteristic solution and single compression front on the slab. -/
theorem coupled_column (d : Program) (c : Release.Branch) {β : ℝ} (hβ : β ∈ slab) :
    ∃ w u, Experiment d c β w u ∧
    (∀ z v, Experiment d c β z v → w = z ∧ Coincide u v) ∧
    (∃ D b, Tracks (signal d w) (front (signal d w)) D b) ∧
    (∀ s D b, Tracks (signal d w) s D b → EqOn s (front (signal d w)) slab) ∧
    (∀ t, ∀ ht : t ∈ slab,
      let k := rateK β (input d w) packet u
      (∀ R : ℝ → ℝ, Monotone (fun x => R x - x) →
        StrictMono (fun x => R x + motion d w t x)) ∧
      w ⟨t,ht⟩ ∈ Icc (0.00133*t) 0.12 ∧
      mass u t = 8/15 ∧
      w ⟨t,ht⟩ + spent d w t = shock (signal d w) t + dragH u t +
        fluidH k u t + solidH k u t + slipH (mix c) u t ∧
      axial d w t - axial d w 0 + storeE u t - 32/315 + w ⟨t,ht⟩ = supply d w t) ∧
    (let a := signal d w
     let X := front a (1/16)
     let J := 1-squeeze (a.a (foot a 1 (1/16)))
     let s := -2*probeCurl (waterV u (1/16)) (-X)
     HasDerivAt (crossVelocity u) s X ∧ 1/8 ≤ s ∧
     HasDerivWithinAt (spatialVelocity a u) s (Ici X) X ∧
     HasDerivWithinAt (spatialVelocity a u) (s/J) (Iic X) X ∧ s < s/J) ∧
    (let k := rateK β (input d w) packet u
     0 < shock (signal d w) 1 ∧ 0 < dragH u 1 ∧ 0 < fluidH k u 1 ∧
     0 < solidH k u 1 ∧ 0 < slipH (mix c) u 1) ∧
    (∀ t ∈ slab, let Δ := front (signal d w) t - front d.base t
      shock (signal d w) t - shock d.base t ∈ Icc (0.01*Δ) (0.109*Δ)) ∧
    (0 < d.gain → ∀ t ∈ slab, front d.base t < front (signal d w) t ↔ clock d.base 1 lag < t) ∧
    d.gain*0.00000000011 ≤ shock (signal d w) 1 - shock d.base 1 ∧
    d.gain*0.000000011 ≤ front (signal d w) 1 - front d.base 1 ∧
    d.gain*0.00000074 ≤ move (signal d w) 1 (1/2) - move d.base 1 (1/2) ∧
    d.gain*0.000014 ≤ move (signal d w) 1 0 - move d.base 1 0 := by
  obtain ⟨w,u,h⟩ := run_exists d (mix_range c) hβ (packet_fits _)
  exact ⟨w,u,h,fun _ _ hv => run_unique (mix_range c) hβ (packet_fits _) h hv,
    ⟨_,_,front_tracks _⟩,fun _ _ _ hs => (capture _ hs).1,
    fun _ ht => ⟨ordered_reference d w ht,temperature hβ h ht,five h ht⟩,
    dynamic_curl _ hβ h.rays,hot hβ h,fun _ ht => heat_per_advance d w ht,
    fun hg _ ht => onset hβ h hg ht,terminal_gain hβ h,advanced_front hβ h,surface_gain hβ h⟩

/-- A single pair of residual bounds controls the shear rays, the whole
material displacement field, front, heat and work rate on the slab. -/
theorem column_error {d : Program} {b β e r : ℝ} {g : Profile} {w : History} {u : Flow}
    (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Run d b β g w u) (z : History) (v : Block)
    (he : dist v (step β (input_cont d z) hg v) ≤ e)
    (hr : ∀ t : slab, |z t - heatIn (input d z) g (safe v) t| ≤ r) :
    let D := 32*(r+12*e)/25
    dist w z ≤ D ∧ Near u (safe v) (D/64 + 2*e) ∧
    ∀ t ∈ slab, |front (signal d w) t-front (signal d z) t| ≤ D/3 ∧
      |shock (signal d w) t-shock (signal d z) t| ≤ 0.07*D ∧
      |power d w t-power d z t| ≤ 0.05*D ∧
      ∀ x ∈ Icc (-1/2:ℝ) 1, |motion d w t x - motion d z t x| ≤ d.gain*D*t^2/32 := by
  obtain ⟨hw,hu,hf⟩ := residual hb hβ hg h z v he hr
  refine ⟨hw,hu,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hf t ht
  exact ⟨h₁,h₂,h₃,fun _ hx => (motion_time_error d w z ht hx.2).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw d.enabled.1) (sq_nonneg t)) (by norm_num))⟩

end Echo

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
#print axioms Kasumi.Bath.coupled_piston
#print axioms Kasumi.Bath.piston_comparison
#print axioms Kasumi.Bath.piston_ambiguity
#print axioms Kasumi.Bath.reversed_observation
#print axioms Kasumi.Reaction.Coupling.active_port
#print axioms Kasumi.Reaction.Coupling.coupled_run
#print axioms Kasumi.Echo.coupled_column
#print axioms Kasumi.Echo.column_error
