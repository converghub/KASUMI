import free_geometry
import free_benchmark
import horizon_snapshot
import horizon_touch
import material_replay
import material_sharp
import material_floor
import sweep_cap
import sweep_record
import sweep_injection
import medium_limit
import medium_mach
import medium_duo_motion
import medium_duo_bounds
import medium_ordinary_trial
import medium_removal
import medium_thin
import medium_mixed_error
import medium_swell_path
import medium_swell_front
import medium_swell_record
import medium_acc_material
import medium_acc_field
import medium_acc_observe
import medium_ann_system
import medium_ann_minimax
import medium_ann_optimum
import medium_ann_record
import medium_ann_heatrecord
import medium_fb_system
import medium_vf_radial
import medium_vf_grid_energy
import medium_vf_particles
import medium_vf_shock_entropy
import medium_vf_history_link
import medium_vf_taylor_chain
import medium_rv_system
import medium_rv_asynchronous
import medium_rv_capacity
import medium_gc_system
import medium_gc_certificate

/-! Launch, contact and reconstruction for three-dimensional bodies.
The finite mesh and the continuum have separate evolution laws.
The last dichotomy concerns removal of a volumetric stress at fixed inertia. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {v : Vec → Vec} {b : Body} {c T : ℝ}

/-- Failure of the initial gradient test forces a velocity change on
every positive time interval of any solution with these initial data. -/
theorem must_change (hv : ContDiff ℝ 1 v) (hT : 0 < T) (h : m.Balance b c T 0)
    (hs : ∀ x ∈ b.region, m.pos 0 x = x) (hu : EqOn (m.vel 0) v b.region)
    (hn : ¬Compatible v b c) :
    ∃ t ∈ Ioc 0 T, ∃ x ∈ b.region, m.vel t x ≠ v x := by
  obtain ⟨u,hu',hw⟩ := initial_window c
  have hs' (t) (ht : t ∈ Icc 0 (min T u)) : t ∈ Icc 0 T :=
    ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hk : m.Balance b c (min T u) 0 :=
    ⟨fun s hm => h.regular s (hs' _ hm),fun s hm => h.mass s (hs' _ hm),
      fun s hm => h.momentum s (hs' _ hm),fun s hm => h.energy s (hs' _ hm)⟩
  by_contra! he
  apply hn
  apply compatible_necessary hv (lt_min hT hu') (hw _ ⟨(lt_min hT hu').le,min_le_right _ _⟩) hk hs
  intro s ht
  rcases ht.1.eq_or_lt with ha|ha
  · rw [← ha]; exact hu
  · exact fun x hx => he s ⟨ha,(hs' s ht).2⟩ x hx

/-- The existence direction needs only almost-everywhere vanishing of
the drift gradient on the shear measure. Uniqueness uses a neighbourhood. -/
theorem flight_iff {d : Drift} (hT : 0 < T) (hp : 0 < dilation c T) :
    (d.flight c).Flow b d c T ↔ ∀ᵐ x ∂b.shear, spatial d.U x = 0 :=
  ⟨fun h => Drift.straight_necessary h.toBalance hT hp,
    fun he => d.flight_flow b c T he fun _ => positive_before hp⟩

/-- The solution and the error witness concern one and the same
material label on the common boundary of gas and liquid. -/
theorem interface_certificate :
    ∃ m : Motion, m.Flow Benchmark.box Grid.bend 1 (1/2) ∧
      let x := Benchmark.point 0 (1/16)
      let l := Grid.reconstruct 0 (1/8) 1
      m.pos (1/2) x ∈ frontier (m.pos (1/2) '' Benchmark.box.liquid) ∩
        frontier (m.pos (1/2) '' Benchmark.box.gas) ∧
      volume (m.pos (1/2) '' Benchmark.box.solid) =
        ENNReal.ofReal (27/8) * volume Benchmark.box.solid ∧
      ‖l.pos (1/2) x - m.pos (1/2) x‖ = 1/512 ∧
      ‖l.vel (1/2) x - m.vel (1/2) x‖ = 1/256 := by
  obtain ⟨m,h⟩ := Benchmark.exists_run
  refine ⟨m,h,?_,Benchmark.measured h⟩
  have ha : Benchmark.box.liquid ⊆ Benchmark.box.region := fun _ q => q.1.1
  have hb : Benchmark.box.gas ⊆ Benchmark.box.region := diff_subset
  rw [(h.transported (Grid.bend_quiet Benchmark.submerged)
    (right_mem_Icc.mpr (by norm_num)) (by norm_num [dilation]) ha hb).2.1]
  exact mem_image_of_mem _ (Benchmark.waterline (by norm_num [abs_le]))

open Horizon Traction

/-- A launch test and a sharp time interval. Uniqueness on occupied labels
also holds against competitors without the single-velocity condition. -/
theorem well_posed_iff (hd : Data b c v) (hb : b.region.Nonempty) (ht : 0 ≤ T) :
    (∃ m, Admissible m b c T v ∧
      ∀ n, Evolution n b c T v → ∀ s ∈ Icc 0 T,
        EqOn (m.pos s) (n.pos s) b.region ∧ EqOn (m.vel s) (n.vel s) b.region) ↔
    0 < dilation c T ∧ Separated v b T := by
  constructor
  · rintro ⟨m,hm,_⟩
    exact (lifespan hd hb ht).mp ⟨m,hm⟩
  · intro he
    obtain ⟨m,hm⟩ := (lifespan hd hb ht).mpr he
    exact ⟨m,hm,fun _ hn _ hs => Horizon.unique hd hb hm hn hs⟩

/-- The two endpoint conventions give different answers on the same data.
The local material balances alone still allow interpenetration. -/
theorem contact_alternatives {water object : Set Vec} (hw : MeasurableSet water)
    (ho : MeasurableSet object) {M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 < C) :
    let B := Boxes.body water object hw ho
    let U := M*C
    Evolution (coast (Boxes.v U)) B 0 T (Boxes.v U) ∧
    ((∃ m, Admissible m B 0 T (Boxes.v U)) ↔ T*U < 1) ∧
    ((∃ m, Boxes.Nonpenetrating m B T U) ↔ T*U ≤ 1) :=
  ⟨launch (Boxes.data hw ho _) (by simp [dilation]),Boxes.interval hw ho hT hM hC,
    Boxes.touch_interval hw ho hT (mul_nonneg hM hC.le)⟩

/-- The two transverse reconstructions reach the bound at a moving
gas-liquid interface, irrespective of which evolution is selected. -/
theorem double_shear_certificate :
    (∃ m, Evolution m testBody 1 (1/2) (Shear.v 1)) ∧
    ∀ m, Evolution m testBody 1 (1/2) (Shear.v 1) →
      let x := sample 0
      let g := Shear.reconstruct 0 (1/8) 0 (1/8) 1
      m.pos (1/2) x ∈ frontier (m.pos (1/2) '' testBody.liquid) ∩
        frontier (m.pos (1/2) '' testBody.gas) ∧
      volume (m.pos (1/2) '' testBody.solid) = ENNReal.ofReal (27/8) * volume testBody.solid ∧
      ‖g.pos (1/2) x - m.pos (1/2) x‖ = 1/512 ∧
      ‖g.vel (1/2) x - m.vel (1/2) x‖ = 1/256 :=
  ⟨⟨_,launch (Shear.data submerged 1) (by norm_num [dilation])⟩,fun _ h => sharp_demo h⟩

open Material

/-- A single ratio separates stability of the undeviated stretch
from the onset of the pair of shears. The critical case satisfies neither. -/
theorem material_boundary {a b k p : ℝ} (hk : 0 < k) (hp : 0 < p)
    (hb : 0 < b) (hab : b ≤ a) :
    (StronglyElliptic k p (axial a b 0) ↔ a < 2*b) ∧
    ((∃ s : ℝ, 0 < s ∧ first k p (axial a b s) 1 2 = 0) ↔ 2*b < a) :=
  ⟨elliptic_iff hk hp hb hab,branch_iff (hb.trans_le hab) hb hk p⟩

/-- Same sampled placement, same local energy and stress off the folds,
but a nonzero minimax radius at the sampled spacing. -/
theorem unresolved_shapes :
    let w := tent Record.step
    Equilibrium w ∧ Equilibrium (-w) ∧
    (∀ X : Vec, (0 ≤ X 2 ∨ ∃ m : ℤ, X 2 = m*Record.step) →
      place w X = place (-w) X) ∧
    (∀ est : ℝ → ℝ, ∃ z ∈ Icc (-Record.step) 0,
      Record.position_error ≤ max |est z - w z| |est z - -(w z)|) ∧
    (∀ᵐ X : Vec, X 2 < 0 → ∀ q, Record.gradient_error ≤
      max |q - grad w X 1 2| |q - grad (-w) X 1 2|) := by
  have hp : 0 < Record.step := by norm_num [Record.step]
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hidden hp
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · rw [show Record.position_error = 2*Record.step by norm_num [Record.position_error,Record.step]]
    exact h₄
  · exact (gradient_cost hp).mono fun _ h hx => (h hx).2

open Material.Pulse
/-- The loads in the nonlinear momentum equation are measured in the
time integral of the spatial maximum. They are different for each pulse. -/
theorem forced_response {r q : ℕ} (hq : q < 2*r) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ n : ℝ, 1 ≤ n ∧ mass n ≤ ε ∧ C*(mass n)^r < (speed n 1 (-1))^q ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (-2:ℝ) 0, |slope n t z| ≤ ε) ∧
      (∀ z, shift n 0 z = 0 ∧ speed n 0 z = 0 ∧ slope n 0 z = 0) ∧
      (∀ t z, z = -2 ∨ z = 0 → traction n t z = fluidTraction ∧ power n t z = 0) ∧
      (∀ t z, ∀ i : Axis, HasDerivAt (fun x => traction n t x i)
        ((![0,128/9 * accel n t z,0] : Vec) i - (![0,forceY n t z,forceZ n t z] : Vec) i) z) ∧
      (∀ t z, ∃ u, HasDerivAt (power n t) u z ∧
        HasDerivAt (fun x => energy n x z) (u + forceY n t z * speed n t z) t) := by
  obtain ⟨n,hn,hs,hm,hl⟩ := loss hq hc he
  exact ⟨n,hn,hm,hl,hs,initial n,fun t z hz =>
    ⟨(Material.Pulse.contact n t z hz).1,(Material.Pulse.contact n t z hz).2.1⟩,momentum n,energy_balance n⟩

/-- For the recorded cell, the computed bound is a maximum over
all kinematic fields with those observations, even with the measure fixed. -/
theorem sharp_material_bound {μ : Measure Vec} [IsProbabilityMeasure μ] {s : Set Vec}
    (hs : MeasurableSet s) (hm : μ.real s = 1/2) :
    IsGreatest {D : ℝ | ∃ c : Cell, c.μ = μ ∧ SameData c ∧
      (∫ x, cellError c x ∂c.μ) = D} (8833/18432) := by
  obtain ⟨c,hc,he,_,hi⟩ := indistinguishable hs hm
  refine ⟨⟨c,hc,he,hi⟩,?_⟩
  rintro _ ⟨d,_,hd,rfl⟩
  exact observed_bound hd

/-- For every oriented initial mesh, all velocities and every fixed finite
schedule. The determinant floor uses the prescribed loads alone in addition
to the initial state. A verified enclosure chain can be supplied afterwards. -/
theorem coupled_schedule {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Sweep.Mesh ι κ} {q : ι → ℝ} (hv : Sweep.Valid M q) (v : ι → ℝ)
    (cs : List (Sweep.Stage ι)) :
    let s := Sweep.start q v
    let A := Sweep.total M s + (cs.map Sweep.limit).sum
    (∃! t, Sweep.Run M cs s t) ∧
    ∀ t, Sweep.Run M cs s t →
      Sweep.Certified M (Sweep.total M s) t ∧
      (∀ i, 0 < A ∧ M.p i/A ≤ jac (Sweep.gradient M t.q i)) ∧
      (∀ X Y, s ∈ X → Sweep.Tube M cs X Y → t ∈ Y) := by
  have hs := Sweep.initial hv v
  exact ⟨Sweep.scheduled hs cs,fun _ h =>
    ⟨Sweep.budget hs h,Sweep.uniform_floor hv h,fun _ _ hx hc => Sweep.run_mem h hs hx hc⟩⟩

section
open Medium
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In the coercive material model the exact continuation obstruction
is a vanishing determinant at one limiting label. Global injectivity is
a separate geometric property. -/
theorem continuous_motion (S : Medium.System H) {q : H} (hq : q ∈ Good S.L S.b.region)
    (v : H) {T : ℝ} (hT : 0 ≤ T) :
    (∃ t > (0:ℝ), ∃ x, Medium.Weak S q v t x) ∧
    ((∃ x, Medium.Weak S q v T x) ↔ ¬ Collapse S q v T) ∧
    (∀ x, Medium.Weak S q v T x →
      (∀ y, Medium.Weak S q v T y → EqOn x y (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, Sweep.Balanced (Medium.energy S (start q v)) (Medium.energy S (x t))
        (account (x t).2.2 0) ∧ Sweep.Nonnegative (account (x t).2.2 0) ∧
        (x t).1 ∈ Metric.closedBall q (Medium.speed S q v T * T)) := by
  refine ⟨local_existence S hq v,?_,fun x hx =>
    ⟨fun _ hy => Medium.unique hx hy,fun _ ht =>
      ⟨(ledger hx ht).1,(ledger hx ht).2,reach hx ht le_rfl⟩⟩⟩
  rw [← collapse_iff S hq v hT,not_not]

theorem global_interfaces (S : Medium.System H) (h : Triangular S.L) (q v : H) :
    ∃ x, ∀ t : ℝ, 0 ≤ t →
      Medium.Weak S q v t x ∧
      (∀ y, Medium.Weak S q v t y → EqOn x y (Icc 0 t)) ∧
      Function.Injective (place S.L (x t).1) ∧
      ∀ A D : Set Vec, A ⊆ S.b.region → D ⊆ S.b.region → Disjoint A D →
        frontier (place S.L (x t).1 '' A) ∩ frontier (place S.L (x t).1 '' D) =
          place S.L (x t).1 '' (frontier A ∩ frontier D) := by
  obtain ⟨x,hx⟩ := global_path S h q v
  refine ⟨x,fun t ht => ⟨hx t ht,fun _ hy => Medium.unique (hx t ht) hy,
    triangular_injective S.L h _,fun _ _ ha hd hs => ?_⟩⟩
  exact disjoint_front S.L S.b.compact (triangular_injective S.L h _).injOn ha hd hs

open scoped NNReal Topology

/-- A full neighborhood of admissible pulses at one prescribed compression
Mach number tests solvability for arbitrary inlets. No common existence
time or stability estimate is imposed on the pulse experiments. -/
theorem ordinary_regime (S : Medium.System H) {q : H} (hq : q ∈ Good S.L S.b.region)
    (v d : H) {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    (∀ u ∈ Metric.ball d ε, ∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched S M v u) q v T x) ↔
      ∀ p : Port H, let U := {S with inlet := p}
        (∃ T > (0:ℝ), ∃ x, OrdinaryMotion U q v T x) ∧
        ∀ T : ℝ, 0 ≤ T → ∀ y, OrdinaryMotion U q v T y →
          (∀ y', OrdinaryMotion U q v T y' → EqOn y y' (Icc 0 T)) ∧
          ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∃ ρ > (0:ℝ),
            ∀ r : ℝ≥0, (r:ℝ) ≤ ρ →
              ∃ J : Inertia U.L U.b, J.weight = r ∧
                ∃ x, Medium.Weak {U with inertia := J} q v T x ∧
                  ∀ t ∈ Icc 0 T, Enclosed U (x t) (y t) A (C * (r:ℝ)) := by
  constructor
  · intro h
    obtain ⟨hfd,hv⟩ := (launch_ball_iff S hq v hM d hε).mp h
    intro p
    let U := {S with inlet := p}
    let Z := unweighted U hv
    obtain ⟨t,ht,x,hx⟩ := local_existence Z hq v
    refine ⟨⟨t,ht,x,(ordinary_iff U hv).mpr hx⟩,fun T hT y hy => ?_⟩
    have hZ := (ordinary_iff U hv).mp hy
    obtain ⟨A,hA⟩ := bound_exists U.L U.b.compact
    obtain ⟨C,hC,ρ,hr,hb⟩ := trajectory_limit hT hZ
    refine ⟨fun _ hy' => Medium.unique hZ ((ordinary_iff U hv).mp hy'),
      A,hA.1,C,hC,ρ,hr,fun r h => ?_⟩
    obtain ⟨w,hw,he⟩ := hb r h
    exact ⟨addMass (physical hv) r,by simp only [addMass,physical_zero,zero_add],
      w,hw,fun s hs => all_labels (S:=U) hA (he s hs)⟩
  · exact fun h u _ => (h (pulse M v u)).1

/-- An ordinary-mass release drives the center and edge in opposite
directions. Every cumulative heat is strictly positive for all positive
times even if its instantaneous rate later vanishes. -/
theorem physical_release :
    let I := physical duo_visible
    let S := twin I
    I.weight = 0 ∧ ∃ x, (∀ t : ℝ, 0 ≤ t →
      OrdinaryMotion S (vec2 0 1) 0 t x ∧
      (∀ y, OrdinaryMotion S (vec2 0 1) 0 t y → EqOn x y (Icc 0 t)) ∧
      Sweep.Balanced (Medium.energy S (start (vec2 0 1) 0)) (Medium.energy S (x t))
        (account (x t).2.2 0) ∧
      (0 < t → Five (x t).2.2) ∧
      ∀ z : ℝ, |z| ≤ 1 → Benchmark.point z ((x t).1 0 + profile z * (x t).1 1) ∈
        frontier (place duoKernel (x t).1 '' lake.liquid) ∩
        frontier (place duoKernel (x t).1 '' lake.gas)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < (x t).1 0 + (x t).1 1 ∧
        (x t).1 0 + 2 * (x t).1 1 < 2 ∧ Split I (x t) := by
  let I := physical duo_visible
  let S := twin I
  have hz : I.weight = 0 := physical_zero _
  obtain ⟨x,hx⟩ := global_path S duo_triangular (vec2 0 1) 0
  refine ⟨hz,x,fun t ht => ⟨(ordinary_iff S duo_visible).mpr (hx t ht),
    fun y hy => Medium.unique (hx t ht) ((ordinary_iff S duo_visible).mp hy),
    (ledger (hx t ht) (right_mem_Icc.mpr ht)).1,fun hp => five_forever I hx hp,
    fun z hh => duo_surface _ hh⟩,?_⟩
  filter_upwards [departing I hx] with t h
  have hl : I.weight ≤ mass1 lake - mass0 lake := hz.le.trans (sub_nonneg.mpr interior_ratio.1.le)
  have hu := h.1
  simp only [Side,if_pos hl] at hu
  exact ⟨hu.1,h.2.1,h⟩

/-- Arbitrary distributed port measures and passive gain. The stress
preimage is controlled in the topology of mass observations. -/
theorem physical_global (S : Medium.System H) (B : Feedback S.L S.b) (q v : H) :
    let W := weighted S
    ∃ x, ∀ T : ℝ, 0 ≤ T →
      OrdinaryMotion W q v T x ∧
      (∀ y, OrdinaryMotion W q v T y → EqOn x y (Icc 0 T)) ∧
      Sweep.Balanced (physicalEnergy W (start q v)) (physicalEnergy W (x T))
        (account (x T).2.2 0) ∧ Sweep.Nonnegative (account (x T).2.2 0) ∧
      Function.Injective (place S.L (x T).1) ∧
      (∀ A D : Set Vec, A ⊆ S.b.region → D ⊆ S.b.region → Disjoint A D →
        frontier (place S.L (x T).1 '' A) ∩ frontier (place S.L (x T).1 '' D) =
          place S.L (x T).1 '' (frontier A ∩ frontier D)) ∧
      ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ ρ > (0:ℝ),
        ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ →
          ∃ y, Medium.Weak (regularize W r hr) q v T y ∧
            ∀ t ∈ Icc 0 T, Enclosed W (y t) (x t) C ε := by
  obtain ⟨x,hx⟩ := feedback_global S B q v
  refine ⟨x,fun T ht => ?_⟩
  have hi := triangular_injective S.L B.triangular (x T).1
  have he := ordinary_ledger (hx T ht) (right_mem_Icc.mpr ht)
  exact ⟨hx T ht,fun _ hy => ordinary_unique (feedbackLift S B) (hx T ht) hy,he.1,he.2,hi,
    fun _ _ ha hd hs => disjoint_front S.L S.b.compact hi.injOn ha hd hs,
    remove_inertia (feedbackLift S B) ht (hx T ht)⟩

/-- At fixed compression the admissible probes are dense but meagre.
Local existence alone is equivalent to unique global evolution. -/
theorem admissible_pulses (S : Medium.System H) (B : Feedback S.L S.b)
    (hf : ¬ FiniteDimensional ℝ H) (q v : H) {M : ℝ} (hM : 1 < M) :
    Dense (accepts S q v M) ∧ IsMeagre (accepts S q v M) ∧
    ∀ u : H, (u ∈ accepts S q v M ↔ u ∈ Set.range (Medium.gram S.L S.b)) ∧
      (u ∈ accepts S q v M ↔ ∃ x, ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion (launched (weighted S) M v u) q v t x ∧
        ∀ y, OrdinaryMotion (launched (weighted S) M v u) q v t y → EqOn x y (Icc 0 t)) :=
  ⟨(pulse_category S B hf q v hM).1,(pulse_category S B hf q v hM).2,
    fun u => ⟨pulse_range S B q v u hM,pulse_dichotomy S B q v u hM⟩⟩

/-- All fluid strips move together with the solid. The common amplitude
in the transverse direction changes the compression and all the rates. -/
theorem active_lake {M : ℝ} (hM : 1 < M) :
    let S := mixedPulse oceanRibbon M
    ¬ FiniteDimensional ℝ Ocean ∧ 0 < tailMass ∧
    ∃ x, HasDerivAt (fun t => (x t : State Ocean).2.1) (Reaction.push (incident M) • mixedMode) 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion S 0 0 t x ∧
        (∀ y, OrdinaryMotion S 0 0 t y → EqOn x y (Icc 0 t)) ∧
        Sweep.Balanced (physicalEnergy S (start 0 0)) (physicalEnergy S (x t))
          (account (x t).2.2 0) ∧
        expand (compress (x t)) = x t ∧
        (∀ u : ℝ, |u| ≤ 1 →
          place streamL (x t).1 (Benchmark.point u 0) ∈
            frontier (place streamL (x t).1 '' lake.liquid) ∩
            frontier (place streamL (x t).1 '' lake.gas)) ∧
        (0 < t → Five (x t).2.2 ∧ ∀ n : ℕ,
          0 < displ streamL (x t).1 (Benchmark.point (ribbonCenter n) 0) 2 ∧
          0 < displ streamL (x t).2.1 (Benchmark.point (ribbonCenter n) 0) 2) := by
  obtain ⟨x,hx⟩ := feedback_global (mixedBase M) (ribbonFeedback oceanRibbon) 0 0
  have hh : ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (mixedPulse oceanRibbon M) 0 0 t x := hx
  refine ⟨ocean_infinite,tail_mass_pos,x,mixed_acceleration oceanRibbon hh,fun t ht => ?_⟩
  have he := ((mixed_path hh).2 t ht).2
  refine ⟨hh t ht,fun _ hy => ordinary_unique (mixedLift M) (hh t ht) hy,
    (ordinary_ledger (hh t ht) (right_mem_Icc.mpr ht)).1,he,?_,fun hp =>
      ⟨mixed_five oceanRibbon hh hM hp,fun n => ?_⟩⟩
  · intro u hu
    rw [disjoint_front (A:=lake.liquid) (B:=lake.gas) _ lake.compact
      (triangular_injective _ stream_triangular _).injOn (fun _ h => h.1.1)
      diff_subset lake.partition.2.1.symm]
    exact mem_image_of_mem _ (surface_line hu)
  · let p := Benchmark.point (ribbonCenter n) 0
    have pos (a : Trio) (ha : 0 < a.2) : 0 < displ streamL (trioUp a) p 2 := by
      change 0 < displ streamL (packOcean a.1 a.2) p 2
      rw [tail_displ,show p 0 = ribbonCenter n from rfl,tail_sample]
      exact mul_pos ha (by unfold tailError; positivity)
    rw [← he]
    exact ⟨pos _ (tail_height_pos hh hM hp),pos _ (tail_speed_pos hh hM hp)⟩

/-- Arbitrary initial velocities and admissible placements. The source and
energy barrier are imposed only in the observed displacement topology. -/
theorem protected_motion (S : Medium.System H) (B : Barrier S.L S.b)
    {q : H} (hq : q ∈ Good S.L S.b.region) (v : H) :
    let W := weighted S
    ∃ x, ∀ T : ℝ, 0 ≤ T →
      OrdinaryMotion W q v T x ∧
      (∀ y, OrdinaryMotion W q v T y → EqOn x y (Icc 0 T)) ∧
      Sweep.Balanced (physicalEnergy W (start q v)) (physicalEnergy W (x T))
        (account (x T).2.2 0) ∧ Sweep.Nonnegative (account (x T).2.2 0) ∧
      ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ ρ > (0:ℝ),
        ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ →
          ∃ y, Medium.Weak (regularize W r hr) q v T y ∧
            ∀ t ∈ Icc 0 T, Enclosed W (y t) (x t) C ε := by
  obtain ⟨x,hx⟩ := barrier_global S B hq v
  refine ⟨x,fun T ht => ?_⟩
  have he := ordinary_ledger (hx T ht) (right_mem_Icc.mpr ht)
  exact ⟨hx T ht,fun _ hy => ordinary_unique (barrierLift S B) (hx T ht) hy,he.1,he.2,
    remove_inertia (barrierLift S B) ht (hx T ht)⟩

/-- Nonuniform volume change, bending and infinitely many fluid strips.
The Euler front uses a second time variable at a fixed port reading. -/
theorem compressible_lake {M : ℝ} (hM : 1 < M) :
    let S := swell M
    ∃ x : ℝ → State Ocean,
      (∀ᶠ t in 𝓝[>] (0:ℝ), (0 < streamPick (x t).1 0 ∧ 0 < streamPick (x t).1 1) ∧
        0 < closing M (x t).2.1 ∧ closing M (x t).2.1 < incident M) ∧
      (¬ HasDerivAt (fun t => Wave.compression (closing M (x t).2.1)) 0 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion S 0 0 t x ∧
        (∀ y, OrdinaryMotion S 0 0 t y → EqOn x y (Icc 0 t)) ∧
        Sweep.Balanced (physicalEnergy S (start 0 0)) (physicalEnergy S (x t))
          (account (x t).2.2 0) ∧
        (0 < t → Five (x t).2.2) ∧
        (∀ i, (x t).2.2.1 i ∈ Icc 0 (share i * (incident M)^2/148)) ∧
        (x t).2.2.2.1 ∈ Icc 0 ((incident M)^2/4) ∧
        (∀ p ∈ lake.region, volumeFloor (incident M) ≤ vol swellL (x t).1 p ∧
          vol swellL (x t).1 p ≤ 2 - volumeFloor (incident M)) ∧
        Set.InjOn (place swellL (x t).1) lake.region ∧
        (∀ u : ℝ, |u| ≤ 1 → place swellL (x t).1 (Benchmark.point u 0) ∈
          frontier (place swellL (x t).1 '' lake.liquid) ∩
          frontier (place swellL (x t).1 '' lake.gas)) ∧
        HasDerivAt (fun s => swellDown (x s)) (swellField M (swellDown (x t))) t ∧
        swellUp (swellDown (x t)) = x t ∧
        ∀ h : 0 < closing M (x t).2.1, ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F →
          Wave.Transmission (incident M) (closing M (x t).2.1) h F ∧
          S.inlet.shock (x t).2.1 = Reaction.heat (closing M (x t).2.1) ∧
          S.inlet.rev (x t).2.1 = Sweep.reversible (closing M (x t).2.1) := by
  obtain ⟨x,h⟩ := barrier_global (swellBase M) swellBarrier (rest_good swellL lake.region) 0
  have hx : ∀ t, 0 ≤ t → OrdinaryMotion (swell M) 0 0 t x := h
  refine ⟨x,swell_launch hx hM,changing_density hM hx,fun t ht => ?_⟩
  have hu := right_mem_Icc.mpr ht
  have hg : (x t).1 ∈ Good swellL lake.region := ((hx t ht).2 _ hu).1
  obtain ⟨hd,he⟩ := swell_path (hx t ht) hu
  obtain ⟨hp,hs⟩ := five_bounds (hx t ht) hu
  refine ⟨hx t ht,fun _ hy => ordinary_unique (swellLift M) (hx t ht) hy,
    (ordinary_ledger (hx t ht) hu).1,swell_five hx hM,hp,hs,swell_geometry (hx t ht) hu,
    swell_injective _ ((swell_good _).mp hg),swell_surface (hx t ht) hu,hd,he,fun hr _ hf => ?_⟩
  obtain ⟨hw,hq,hr',_⟩ := front_at_reading hr hf
  exact ⟨hw,hq,hr'⟩

/-- Direct comparison to eleven rounded CAE readings. No numerical
reference trajectory or exact quadrature of the solid is required. -/
theorem measured_endpoint {x : ℝ → State Ocean} (hx : OrdinaryMotion (swell 2) 0 0 2 x) :
    massGap lake (displ swellL (x 2).1) (displ swellL sampleQ) ≤ 3939/1000 ∧
    massGap lake (displ swellL (x 2).2.1) (displ swellL sampleV) ≤ 1958/1000 ∧
    (∀ i, |(x 2).2.2.1 i - sampleLoss i| ≤ sampleRadius i) ∧
    |(x 2).2.2.2.1 - 3617/1000000| ≤ 246383/1000000 ∧
    ∃ i, 1/17500000 ≤ |(x 2).2.2.1 i - sampleLoss i| :=
  ⟨(swell_sample hx).1,(swell_sample hx).2,sample_channel_error hx⟩

open Driven

/-- Nonempty time window for each strictly supersonic incident normal Mach. -/
theorem accelerating_front {M : ℝ} (hM : 1 < M) :
    ∃ c b Q U R V X, Experiment M c b Q U R V X ∧
      ∀ (F : Wave.Profile) (ρl ρs : ℝ), ContDiff ℝ 1 F → 0 < ρl → 0 < ρs →
        let p := wallP M b R
        ∃ L s t : ℝ, 0 < L ∧ 0 < s ∧ s < t ∧ ∀ u ∈ Icc s t,
          Joined M c b Q U R V F u ∧ Receiver b p L ρl ρs (modulus b p) (loss b p) u ∧
          Driven.Ledger M b R V F L ρl ρs (modulus b p) (loss b p) u := by
  obtain ⟨c,b,Q,U,R,V,X,h⟩ := experiment hM
  exact ⟨c,b,Q,U,R,V,X,h,fun _ _ _ hf hl hs => coupled_interval h hf hl hs⟩

/-- The dyadic readings, both materials and the continuum of
shock-aligned gas comparisons refer to one and the same solution. -/
theorem certified_front :
    ∃ c b Q U R V X, Experiment 2 c b Q U R V X ∧
      let p := wallP 2 b R
      let k := modulus b p
      let d := loss b p
      Reading b p ∧
      (∀ t ∈ Icc (1/2:ℝ) 1, Joined 2 c b Q U R V sampleShear t ∧
        Receiver b p (1/8) 1 3 k d t ∧ Driven.Ledger 2 b R V sampleShear (1/8) 1 3 k d t ∧
        MaterialError b p t ∧ ∀ u ∈ Icc (0:ℝ) 1, FieldError R V X u t) ∧
      (∀ i, |measuredHeat i - (∫ t in (1/2:ℝ)..1, fiveHeat 2 b d t i)| ≤ radiusHeat i) ∧
      |mechanical 2 b R V (1/8) 1 3 k 1 - mechanical 2 b R V (1/8) 1 3 k (1/2) +
        compressionWork 2 b R V * ((1-(1/2)^6)/6) + (∑ i, measuredHeat i) -
        Driven.supply 2 * ((1-(1/2)^6)/6)| ≤ 44/10^11 := by
  obtain ⟨c,b,Q,U,R,V,X,h⟩ := experiment (M := 2) (by norm_num)
  have hr := read_two h.layer h.inverse
  have hf : ContDiff ℝ 1 sampleShear :=
    ((contDiff_snd.mul contDiff_fst).add ((contDiff_fst.pow 2).div_const 2)).div_const 8
  have link (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) :=
    h.link sampleShear (1/8) 1 3 _ _ t hf (by norm_num) one_pos (by norm_num)
      (tune h.location h.pressure) (record_window hr ht)
  refine ⟨c,b,Q,U,R,V,X,h,hr,?_,heat_record hr,?_⟩
  · intro t ht
    obtain ⟨hj,hw,hl⟩ := link t ht
    exact ⟨hj,hw,hl,material_error hr ht hw,fun u hu => field_error h.layer h.inverse u hu t ht⟩
  · obtain ⟨_,hw,hl⟩ := link 1 (by constructor <;> norm_num)
    have hp := (record_window hr (left_mem_Icc.mpr (by norm_num : (1/2:ℝ) ≤ 1))).2.1
    have he := (ledger_window hl hw (by norm_num : (0:ℝ)<1/2) (by norm_num) hp).2.2
      measuredHeat radiusHeat (heat_record hr)
    have hs : ∑ i, radiusHeat i = 44/10^11 := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_four]
      change (0:ℝ)+(44/10^12+88/10^12+132/10^12+176/10^12) = _
      norm_num
    simpa only [one_pow,hs] using he

open Annulus

/-- A shock-relative Mach number fixes the gas. The liquid and solid
parameters remain free, with the compatible outer loading in CoupledRing. -/
theorem cylindrical_contact {M : ℝ} (hM : 1 < M) :
    ∃ c b Q U R V X, RingExperiment M c b Q U R V X :=
  Annulus.experiment hM

/-- In a concentric liquid band, for instantaneous measurements of
the two corrected differences, even nonlinear estimators have a sharp
floor. There is one and only one best intermediate radius. -/
theorem optimal_sensor {H q u ε : ℝ} (hH : 0 < H) (hq : 0 < q)
    (hu : q < u) (hε : 0 < ε) :
    let x := optimalRadius H q u
    x ∈ Ioo q u ∧ Minimax H q x u ε ∧
    ∀ m ∈ Ioo q u, Minimax H q m u ε ∧
      (m ≠ x → liquidCap H q x u ε < liquidCap H q m u ε) := by
  obtain ⟨hl,hr,_⟩ := inside_optimum hH hq hu
  exact ⟨⟨hl,hr⟩,minimax hH hq hl hr hε,fun _ hm =>
    ⟨minimax hH hq hm.1 hm.2 hε,fun he => (strict_optimum hH hq hm.1 hm.2 he hε).2⟩⟩

/-- A single solution supplies the moving gas, both material regions,
the measurement inverse and the nine binary64 comparisons. -/
theorem certified_ring :
    ∃ c b Q U R V X, RingExperiment 2 c b Q U R V X ∧
      RingReading b (wallP 2 b R) ∧
      (∀ t : ℝ, 0 < t → Annulus.Joined 2 c b Q U R V spiral t ∧
        CoupledRing 2 b t R V (1/8) (1/4) 1 3 (1/4) (1/32) 2 (1/16) (3/4) (1/2) ∧
        ∀ u ∈ Icc (0:ℝ) 1, Annulus.FieldError R V X u t) ∧
      (∀ i, |savedFive i -
        irreversible 2 b (5/4) (1/8) (1/4) (1/4) (1/32) (1/16) (3/4) (1/2) i| ≤ savedLimit i) ∧
      (∑ i, |savedFive i -
        irreversible 2 b (5/4) (1/8) (1/4) (1/4) (1/32) (1/16) (3/4) (1/2) i|) ≤ 56/10^13 := by
  obtain ⟨c,b,Q,U,R,V,X,h⟩ := cylindrical_contact (M := 2) (by norm_num)
  have hr := Annulus.read_two h.layer h.chart
  refine ⟨c,b,Q,U,R,V,X,h,hr,?_,heat_reading hr.bracket,heat_deviation hr.bracket⟩
  intro t ht
  refine ⟨h.contact spiral periodic_shear.1 t ht,?_,
    fun u hu => Annulus.field_error h.layer h.chart u hu t ht⟩
  apply h.link <;> first | exact ht | norm_num

open Annulus.Feedback

/-- The outer pressure is an input. The gas traction is an output of the
same evolution as both material regions, for any positive finite cell count. -/
theorem pressure_feedback {n : ℕ} (S : Feedback.Model n) {u : Phase n}
    (hu : u.1 = 0) (hi : u ∈ admissible n) {β : ℝ} (hb : 0 ≤ β) (s : ℝ) :
    ∃ x, Evolution S u β s x ∧ ∀ y, Evolution S u β s y → EqOn x y (Ici 0) := by
  obtain ⟨x,hx⟩ := forward S u β s hu hi hb
  exact ⟨x,hx,fun _ => forward_unique S u β s hx⟩

/-- Every observation time on one trajectory, any number of gas cells,
and either sign of the pressure pulse. -/
theorem pulse_experiment (n : ℕ) {a : ℝ} (ha : -1 < a) :
    ∃ x, Evolution (standard n a) (seed n) (3/4) (1/2) x ∧
    ∀ T : ℝ, 1/2 ≤ T → ∀ t ∈ Icc 0 T, Caps a x T t ∧
      ∀ (r : ℝ) (y : Fin 5 → ℝ),
        |r - Real.sqrt (Feedback.q (x t))| ≤
          deviation (Real.sqrt (lowQ a)) (Real.sqrt (highQ a)) r ∧
        ∀ i, |y i - accumulated (standard n a) (3/4) (1/2) x t i| ≤
          deviation (floors t i) (limits n a t i) (y i) := by
  obtain ⟨x,hx,_⟩ := pressure_feedback (standard n a) (by rfl) (seed_good n)
    (show (0:ℝ) ≤ 3/4 by norm_num) (1/2)
  refine ⟨x,hx,?_⟩
  intro T hT t ht
  have path := hx.allTime T (ht.1.trans ht.2)
  exact ⟨caps ha hT path ht,reading_error ha hT path ht⟩

/-- Substituting the endpoint excess in the five-channel mechanical
balance incurs exactly the signed history integral shown here. -/
theorem corrected_balance {n : ℕ} {S : Feedback.Model n} {z : Phase n}
    {β s b : ℝ} {x : ℝ → Phase n} (hx : Evolution S z β s x) (hb : 0 ≤ b) :
    Feedback.mechanical S β s b (x b) - Feedback.mechanical S β s 0 z +
      (∫ t in (0:ℝ)..b, Feedback.compression (x t)) +
      ((∑ i, (Feedback.K (x b) i - Feedback.K z i) / Feedback.V (x b) i) +
        spent S x b b + β*s^2*b) =
    (∫ t in (0:ℝ)..b, input S β s t (x t)) +
      ∑ i, ∫ t in (0:ℝ)..b, (Feedback.V (x t) i / Feedback.V (x b) i - 1) *
        HeatPath.source S x i t := by
  rw [← HeatPath.cell_bias hx hb,← hx.ledger b hb]
  ring

open Feedback.Radial Filter

/-- The same exterior load drives the continuum and every mesh. -/
theorem radial_continuum {d : LoadModel} {c a κ β : ℝ} {F : ℝ → ℝ}
    (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c) (ha : c/2 < a) (hk : 0 ≤ κ)
    (hβ : 0 ≤ β) (hF : Differentiable ℝ F) (s : ℝ) :
    (∀ t : ℝ, 0 ≤ t →
      (∀ X Y Z, X^2 + Y^2 ≤ Radial.scale c t → GasPoint c a κ F t X Y Z) ∧
      (∀ X Y, X^2 + Y^2 = Radial.scale c t → GasWall c a κ t X Y) ∧
      (∃ T U, LoadBalance d (Radial.scale c t) (c*t) c (effective c a κ t (1/2))
        (effective c a κ t (1/2) - Radial.exterior d c a κ t) T U ∧
        ShellLocal d (Radial.scale c) (fun u => c*u) t c T U ∧
        SleeveLaws d (Radial.scale c t) β s t) ∧
      HasDerivAt (continuousMechanical d c a κ β s F)
        (-Radial.exterior d c a κ t*(c*t)+β*s*(sleeveSpeed d β s t+s)-gasCompression c a κ t -
          ∑ i, powers d c κ β s t i) t) ∧
    (∀ n : ℕ, let S := Radial.model n hd hb hc hk a
      let z := Radial.sample n c a κ
      Evolution S (z 0) β s z ∧ (∀ y, Evolution S (z 0) β s y → EqOn y z (Ici 0)) ∧
      (∀ t i, accumulated S β s z t i = ∫ r in (0:ℝ)..t, powers d c κ β s r i) ∧
      (∀ t, Feedback.inside (z t) + (∑ i, Feedback.kinetic S (z t) i) +
        (∫ x in (0:ℝ)..(1/2), (F x)^2/2) = gasTotal c a κ F t - c*Radial.step n/4) ∧
      |Feedback.pressure S (z 0) 0 - effective c a κ 0 0| = c*Radial.step n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t x : ℝ, x ∈ Icc 0 (1/2:ℝ) →
      ∃ i : Fin (n+1), x ∈ Icc (node i - Radial.step n) (node i) ∧
      |Feedback.pressure (Radial.model n hd hb hc hk a) (Radial.sample n c a κ t) i -
        effective c a κ t x| < ε) := by
  refine ⟨fun t ht => ⟨fun _ _ Z h => gas_point hc ha hk hF ht h Z,
    fun _ _ h => gas_wall hc a κ t h, continuous_contact hd hb hc a κ β s t,
    continuous_mechanical_rate hd hc hF.continuous a κ β s t⟩,?_,?_⟩
  · intro n
    obtain ⟨he,hu⟩ := sample_unique n hd hb hc ha hk hβ s
    exact ⟨he,hu,sample_accumulated n hd hb hc hk a β s,
      sample_total n hd hb hc hk hF.continuous a,(sample_error_sharp hd hb hc hk a n).1⟩
  · intro ε hε
    filter_upwards [sample_limit hd hb hc hk a ε hε] with n hn
    intro t x hx
    obtain ⟨i,hi,_,_,hp,_⟩ := hn t x hx
    exact ⟨i,hi,hp⟩

open Feedback.Shock

/-- The transported shear, the material geometry, the two heat
measures and the entropy flux use the very same normal speed and physical coordinate. -/
theorem shock_vortex {M κ : ℝ} {F : Profile2} (hM : 1 < M) (hκ : 0 < κ)
    (hf : Shock.Regular F) (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∀ t x y z, Conservation hM hκ (Shock.axial hM hκ F) t x y z) ∧
    (∀ t (A : Set Triple), Function.Bijective (deform hM hκ F t) ∧
      deform hM hκ F t '' frontier A = frontier (deform hM hκ F t '' A)) ∧
    (∀ a y, let w := -deriv (fun b => F b y) a / M
      Tendsto (fun t => -(deriv (fun r => Shock.axial hM hκ F t r y)
        (Shock.position M κ (a+t)))) atTop (𝓝 (w / Shock.down M))) ∧
    (0 < bulkPower M ∧ bulkPower M < Reaction.heat (incident M)) ∧
    (∀ (φ : ℝ → ℝ) (B : ℝ), Continuous φ → (∀ x, |φ x| ≤ B) →
      Tendsto (fun k => ∫ x, φ x * spatialDensity hM k id x)
        (𝓝[>] 0) (𝓝 (φ 0 * bulkPower M)) ∧
      Tendsto (fun k => ∫ x, φ x * spatialDensity hM k (fun _ => Shock.down M) x)
        (𝓝[>] 0) (𝓝 (φ 0 * Reaction.heat (incident M))) ∧
      Tendsto (fun k => ∫ x, φ x * spatialDensity hM k (Shock.adiabatic M) x)
        (𝓝[>] 0) (𝓝 (φ 0 * entropyMass M))) :=
  ⟨fun t x y => conserved hM hκ (Shock.transport hM hκ hf t x y),
    surfaces hM hκ hc,fun a y => (curl_jump hM hκ hf a y).2,
    bulk_strict hM,fun _ _ h b => ⟨(spatial_deltas hM h b).1,
      (spatial_deltas hM h b).2,entropy_delta hM h b⟩⟩

open Feedback.Rebound

/-- One time for the reversal in the continuum and on every finite grid.
The pressure error can attain its positive uniform bound in the same cycle. -/
theorem heat_reversal {d : LoadModel} {c a κ β : ℝ} {F : ℝ → ℝ}
    (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c) (ha : c/2+4*κ*c^2/3 < a)
    (hk : 0 < κ) (hβ : 0 ≤ β) (hF : Differentiable ℝ F) (s : ℝ) :
    (∀ t : ℝ, 0 ≤ t →
      (∀ X Y Z, X^2 + Y^2 ≤ Radial.scale c (t-1) → GasPoint c a κ F (t-1) X Y Z) ∧
      (∀ X Y, X^2 + Y^2 = Radial.scale c (t-1) → GasWall c a κ (t-1) X Y) ∧
      (let Q := fun r => Radial.scale c (r-1)
       let H := fun r => c*(r-1)
       let P := effective c a κ (t-1) (1/2)
       ∃ T U, LoadBalance d (Q t) (H t) c P (P - Radial.exterior d c a κ (t-1)) T U ∧
         ShellLocal d Q H t c T U ∧ SleeveLaws d (Q t) β s t) ∧
      HasDerivAt (Rebound.storage d c a κ β s F)
        (-Radial.exterior d c a κ (t-1)*(c*(t-1))+β*s*(sleeveSpeed d β s t+s)-
         gasCompression c a κ (t-1) - ∑ i, powers d c κ β s (t-1) i) t) ∧
    (∀ t : ℝ, 0 < t → ∀ Z, Crossing (Rebound.excess c a κ t - released c κ F t Z)
      (1 + Rebound.delay c) t) ∧
    (∀ n : ℕ, let S := shifted n hd hb hc hk.le a
      let z := Rebound.state n c a κ
      Evolution S (z 0) β s z ∧ (∀ y, Evolution S (z 0) β s y → EqOn y z (Ici 0)) ∧
      (∀ t i, accumulated S β s z t i = ∫ r in (0:ℝ)..t, powers d c κ β s (r-1) i) ∧
      (∀ t : ℝ, 0 < t → ∀ Z,
        HeatPath.bias S (z 0) z t t = Rebound.excess c a κ t - released c κ F t Z ∧
        Crossing (HeatPath.bias S (z 0) z t t) (1 + Rebound.delay c) t) ∧
      |Feedback.pressure S (z 1) 0 - effective c a κ 0 0| = c*Radial.step n) := by
  refine ⟨fun t ht => ⟨fun _ _ Z h => interior_gas hc ha hk.le hF ht h Z,
    fun _ _ h => gas_wall hc a κ (t-1) h, physical_contact hd hb hc a κ β s t,
    Rebound.storage_rate hd hc hF.continuous a κ β s t⟩,
    fun _ ht => field_signs hc hk a F ht, fun n => ?_⟩
  have h := shifted_unique n hd hb hc ha hk.le hβ s
  refine ⟨h.1,h.2,shifted_accumulated n hd hb hc hk.le a β s,fun t ht Z => ?_,
    (shifted_error_sharp n hd hb hc hk.le a).1⟩
  have he := grid_gap n hd hb hc hk.le a F ht.le Z
  exact ⟨he, he.symm ▸ field_signs hc hk a F ht Z⟩

end

section
open Medium Medium.Global

/-- Two observations on regularized solutions decide existence for the
original material law. Failure produces simultaneous witnesses. -/
theorem material_dichotomy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Medium.System H) (safe : Protected S.L S.b)
    {q : H} (hq : q ∈ Good S.L S.b.region) (v : H) {T : ℝ} (hT : 0 ≤ T) :
    ((∃ x, Medium.Weak S q v T x) ↔ Global.Separated S q v T) ∧
    (Global.Separated S q v T ↔ BoundedFamily S q v T) ∧
    ((¬ ∃ x, Medium.Weak S q v T x) ↔
      ∀ E : ℝ, ∀ δ > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ,
        ∃ x, Global.Motion (bulk S) r q v T x ∧ ∃ t ∈ Icc 0 T,
          E < guard S.L S.b (x t).1 ∧ ∃ p ∈ S.b.region, vol S.L (x t).1 p < δ) := by
  refine ⟨margin_iff hq hT,⟨separated_bounded hq,fun hb =>
    (margin_iff hq hT).mp ((original_iff safe hq hT).mpr hb)⟩,
    fun hn E _ hd => joint_failure safe hq hT hn E hd,?_⟩
  intro hf he
  obtain ⟨M,hm⟩ := (original_iff safe hq hT).mp he
  obtain ⟨ρ,hρ,h⟩ := hf M 1 one_pos
  obtain ⟨r,hr,x,hx,hu⟩ := hm ρ hρ
  obtain ⟨y,hy,t,ht,hg,_⟩ := h r hr
  rw [motion_unique hy hx ht] at hg
  exact not_le_of_gt hg (hu t ht)

end

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.must_change
#print axioms Kasumi.FreeBoundary.flight_iff
#print axioms Kasumi.FreeBoundary.interface_certificate
#print axioms Kasumi.FreeBoundary.well_posed_iff
#print axioms Kasumi.FreeBoundary.contact_alternatives
#print axioms Kasumi.FreeBoundary.double_shear_certificate
#print axioms Kasumi.FreeBoundary.material_boundary
#print axioms Kasumi.FreeBoundary.unresolved_shapes
#print axioms Kasumi.FreeBoundary.forced_response
#print axioms Kasumi.FreeBoundary.sharp_material_bound
#print axioms Kasumi.FreeBoundary.coupled_schedule
#print axioms Kasumi.FreeBoundary.continuous_motion
#print axioms Kasumi.FreeBoundary.global_interfaces
#print axioms Kasumi.FreeBoundary.ordinary_regime
#print axioms Kasumi.FreeBoundary.physical_release
#print axioms Kasumi.FreeBoundary.physical_global
#print axioms Kasumi.FreeBoundary.admissible_pulses
#print axioms Kasumi.FreeBoundary.active_lake
#print axioms Kasumi.FreeBoundary.protected_motion
#print axioms Kasumi.FreeBoundary.compressible_lake
#print axioms Kasumi.FreeBoundary.measured_endpoint
#print axioms Kasumi.FreeBoundary.accelerating_front
#print axioms Kasumi.FreeBoundary.certified_front
#print axioms Kasumi.FreeBoundary.cylindrical_contact
#print axioms Kasumi.FreeBoundary.optimal_sensor
#print axioms Kasumi.FreeBoundary.certified_ring
#print axioms Kasumi.FreeBoundary.pressure_feedback
#print axioms Kasumi.FreeBoundary.pulse_experiment
#print axioms Kasumi.FreeBoundary.corrected_balance
#print axioms Kasumi.FreeBoundary.radial_continuum
#print axioms Kasumi.FreeBoundary.shock_vortex
#print axioms Kasumi.FreeBoundary.heat_reversal
#print axioms Kasumi.FreeBoundary.material_dichotomy
