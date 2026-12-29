import ImpactEntropyTrack

/-! Separate material boundaries. Every side contribution at either
contact vanishes for each of its two neighbours, without imposing equality
of their entropy values or tangential velocities. -/
noncomputable section
namespace Kasumi.Impact.Entropy
open Coupled Wedge

variable {S : Stack} (w : Window S) (G W : ℝ → ℝ) (u : ℝ) (φ : Scalar)

def initial : Scalar :=
  beside (still 0)
    (sample φ (fluid S.gas.a.g G)
      (S.gas.forwardPair S.gasSignal S.f 0 0 (still w.left) (still 0)))
    (beside (still S.depth)
      (sample φ (fluid S.liquid.g W) (.cell (still 0) (still S.depth) S.rest))
      (sample φ (fun _ _ => u) (.cell (still S.depth) (still w.right) S.unloaded)))

def middle : Scalar :=
  beside (still S.depth)
    (beside (path 0 0 S.water.v)
      (sample φ (fluid S.gas.a.g G) w.gas)
      (sample φ (fluid S.liquid.g W) (S.water.forwardPair S.liquidSignal S.g
        S.depth S.arrive (path 0 0 S.water.v) (still S.depth))))
    (sample φ (fun _ _ => u) (.cell (still S.depth) (still w.right) S.unloaded))

def final : Scalar :=
  beside (path S.depth S.arrive S.speed)
    (beside (path 0 0 S.water.v)
      (sample φ (fluid S.gas.a.g G) w.gas)
      (sample φ (fluid S.liquid.g W) (Window.liquid S)))
    (sample φ (fun _ _ => u) w.solid)

def gasCut (y : ℝ) :=
  S.gas.trackCut S.liquid.load S.gasSignal 0 0 (still w.left) (path 0 0 S.water.v) G φ y

def initialCut (y : ℝ) :=
  S.gas.forwardCut S.gasSignal S.f 0 0 (still w.left) (still 0) G φ y +
    (cut φ (still 0) (still S.depth) S.rest (W S.liquid.entropy) y +
      cut φ (still S.depth) (still w.right) S.unloaded u y)

def middleCut (y : ℝ) :=
  gasCut w G φ y + S.water.forwardCut S.liquidSignal S.g S.depth S.arrive
    (path 0 0 S.water.v) (still S.depth) W φ y +
    cut φ (still S.depth) (still w.right) S.unloaded u y

def finalCut (y : ℝ) :=
  gasCut w G φ y + S.water.trackCut S.load S.liquidSignal S.depth S.arrive
    (path 0 0 S.water.v) (path S.depth S.arrive S.speed) W φ y +
    (cut φ (path S.depth S.arrive S.speed) (path S.depth S.arrive S.solid.c) S.loaded u y +
      cut φ (path S.depth S.arrive S.solid.c) (still w.right) S.unloaded u y)

def incidentSource :=
  span w.start 0 (path 0 0 S.gas.s) φ * S.gas.incidentRate G

def gasSource (S : Stack) (a b : ℝ) :=
  span a b (path 0 0 (S.gas.tip S.liquid.load)) φ * S.gas.reflectedRate S.liquid.load G

def transmittedSource (S : Stack) :=
  span 0 S.arrive (path 0 0 S.water.s) φ * S.water.incidentRate W

def liquidSource :=
  span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) φ *
    S.water.reflectedRate S.load W

variable {φ}

theorem sides (h : w.Supported φ) :
    Vanishes φ ∧ (∀ z : X, z 1 = w.left → φ z = 0) ∧ (∀ z : X, z 1 = w.right → φ z = 0) := by
  refine ⟨?_,fun z he => h z (fun hz => hz.2.2.1.ne he.symm),
    fun z he => h z (fun hz => hz.2.2.2.1.ne he)⟩
  intro z hz
  apply h z
  rintro ⟨_,_,_,_,a,b,c,d⟩
  rcases hz with e|e|e|e
  · exact a.ne e.symm
  · exact b.ne e
  · exact c.ne e.symm
  exact d.ne e

theorem gas_balance {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ w.finish) (hab : a < b)
    (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ) :
    Balance a b (still w.left) (path 0 0 S.water.v) (sample φ (fluid S.gas.a.g G) w.gas)
      (gasCut w G φ a) (gasCut w G φ b) 0 0 (gasSource G φ S a b) := by
  obtain ⟨hw,hl,_⟩ := sides w hs
  have h := S.gas.track_balance S.liquid.load S.gasSignal 0 0 (still w.left)
    (path 0 0 S.water.v) G (w.gas_valid ha hb) ha hab hp hw
  exact h.closed (edge_zero hl _ _ _ _) (impermeable (fun _ => (S.gas.transmit_v S.liquid).symm)
    _ _ _ _)

theorem resting_balance {a b : ℝ} (hab : a < b) (hp : ContDiff ℝ 1 φ)
    (hs : w.Supported φ) :
    Balance a b (still S.depth) (still w.right)
      (sample φ (fun _ _ => u) (.cell (still S.depth) (still w.right) S.unloaded))
      (cut φ (still S.depth) (still w.right) S.unloaded u a)
      (cut φ (still S.depth) (still w.right) S.unloaded u b) 0 0 0 := by
  obtain ⟨hw,_,hr⟩ := sides w hs
  have h := Balance.panel w.resting hab hp hw (fun _ _ => u) u (fun _ _ _ => rfl)
  exact h.closed (impermeable (fun _ => rfl) _ _ _ _) (edge_zero hr _ _ _ _)

theorem solid_balance (h : S.Oriented) (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ) :
    let l := path S.depth S.arrive S.speed
    let m := path S.depth S.arrive S.solid.c
    let r := still w.right
    Balance S.arrive w.finish l r (sample φ (fun _ _ => u) w.solid)
      (cut φ l m S.loaded u S.arrive + cut φ m r S.unloaded u S.arrive)
      (cut φ l m S.loaded u w.finish + cut φ m r S.unloaded u w.finish) 0 0 0 := by
  obtain ⟨hw,_,hr⟩ := sides w hs
  have hv := w.solid_valid h
  simp only [Window.solid,Row.valid,Row.east,Row.west,Row.first,Row.last] at hv
  obtain ⟨p,q,_,j⟩ := hv
  have l := Balance.panel p w.late hp hw (fun _ _ => u) u (fun _ _ _ => rfl)
  have r := Balance.panel q w.late hp hw (fun _ _ => u) u (fun _ _ _ => rfl)
  have k := l.join r (Entropy.continuity p q j hp u)
  simpa only [Window.solid,sample_join,Row.east,add_zero] using
    k.closed (impermeable (fun _ => rfl) _ _ _ _) (edge_zero hr _ _ _ _)

theorem initial_balance (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ) :
    Balance w.start 0 (still w.left) (still w.right) (initial w G W u φ)
      (initialCut w G W u φ w.start) (initialCut w G W u φ 0) 0 0 (incidentSource w G φ) := by
  obtain ⟨hw,hl,_⟩ := sides w hs
  have p := S.gas.forward_balance S.gasSignal S.f 0 0 (still w.left) (still 0)
    G w.before_valid.1 w.early hp hw
  have j := p.closed (edge_zero hl _ _ _ _) (impermeable (fun _ => rfl) _ _ _ _)
  have q : Panel w.start 0 (still 0) (still S.depth) S.rest := w.before_valid.2.1.1
  have r := Balance.panel q w.early hp hw (fluid S.liquid.g W) (W S.liquid.entropy)
    (fun z _ _ => congrArg W (S.liquid.entropy_branch _ _ z))
  have k := r.closed (impermeable (fun _ => rfl) _ _ _ _) (impermeable (fun _ => rfl) _ _ _ _)
  simpa only [add_zero] using j.adjacent (k.adjacent (resting_balance w u w.early hp hs))

theorem middle_balance (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ) :
    Balance 0 S.arrive (still w.left) (still w.right) (middle w G W u φ)
      (middleCut w G W u φ 0) (middleCut w G W u φ S.arrive) 0 0
      (gasSource G φ S 0 S.arrive + transmittedSource W φ S) := by
  have p := gas_balance w G le_rfl w.late.le S.time_pos hp hs
  have q := S.water.forward_balance S.liquidSignal S.g S.depth S.arrive
    (path 0 0 S.water.v) (still S.depth) W w.during_valid.1.2.1 S.time_pos hp (sides w hs).1
  have k := q.closed (impermeable (fun _ => rfl) _ _ _ _) (impermeable (fun _ => rfl) _ _ _ _)
  simpa only [add_zero] using (p.adjacent k).adjacent (resting_balance w u S.time_pos hp hs)

theorem final_balance (h : S.Oriented) (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ) :
    Balance S.arrive w.finish (still w.left) (still w.right) (final w G W u φ)
      (finalCut w G W u φ S.arrive) (finalCut w G W u φ w.finish) 0 0
      (gasSource G φ S S.arrive w.finish + liquidSource w W φ) := by
  have p := gas_balance w G S.time_pos.le le_rfl w.late hp hs
  have q := S.water.track_balance S.load S.liquidSignal S.depth S.arrive
    (path 0 0 S.water.v) (path S.depth S.arrive S.speed) W w.liquid_valid le_rfl w.late hp
      (sides w hs).1
  have k := q.closed (impermeable (fun _ => rfl) _ _ _ _) (impermeable (fun _ => rfl) _ _ _ _)
  simpa only [add_zero] using (p.adjacent k).adjacent (solid_balance w u h hp hs)

end Kasumi.Impact.Entropy
#print axioms Kasumi.Impact.Entropy.sides
#print axioms Kasumi.Impact.Entropy.gas_balance
#print axioms Kasumi.Impact.Entropy.resting_balance
#print axioms Kasumi.Impact.Entropy.solid_balance
#print axioms Kasumi.Impact.Entropy.initial_balance
#print axioms Kasumi.Impact.Entropy.middle_balance
#print axioms Kasumi.Impact.Entropy.final_balance
