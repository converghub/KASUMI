import CoupledMirror

/-! Thermally connect the populations. Add a symmetric heat exchange
network to fields independent of x₃ in temperature. A manufactured
counterflow carries exactly the energy required by each phase through
the x₃ faces. No Fourier closure for this extra flux is asserted. -/
noncomputable section
namespace Kasumi.Coupled.Exchange
open Finset Chart Seam Balance Example
open Crossing (Profile Params)
open Coexist (Label side)

def Across (v : Scalar) : Prop :=
  Differentiable ℝ v ∧ ∀ x s, v (ray 3 x s) = v x

def correction (w : Scalar) : Current :=
  fun k x => if k = 3 then x 3 * w x else 0

def adjust (b : Body) (w : Scalar) : Body := { b with
  q := fun x i => b.q x i - correction w i.succ x }

theorem thermal_eq (b : Body) (w : Scalar) :
    thermal (adjust b w) = thermal b - correction w := by
  funext k x
  cases k using Fin.cases with
  | zero => simp [thermal,adjust,mass,correction]
  | succ i => simp [thermal,adjust,mass,add_sub_assoc]

theorem energy_eq (b : Body) (w : Scalar) :
    total (adjust b w) = total b - correction w := by
  funext k x
  simp only [total,thermal_eq,Pi.sub_apply]
  change thermal b k x - correction w k x + mass b k x * (b.W (b.F x) - kinetic b x) +
    (∑ i, momentum b i k x * b.v x i) = _
  ring

variable {w : Scalar} {z : X}

theorem diff (hw : Across w) (k : Slot) :
    DifferentiableAt ℝ (correction w k) z := by
  by_cases h : k = 3
  · simp only [correction,h,if_true]
    exact (differentiableAt_apply (3 : Slot) z).mul (hw.1 z)
  · unfold correction
    simp [h]

theorem rate (hw : Across w) (z : X) : divergence (correction w) z = w z := by
  have value (k : Slot) : dx k (correction w k) z = if k = 3 then w z else 0 := by
    by_cases h : k = 3
    · subst k
      apply (along (diff hw 3) 3).unique
      simp only [correction,if_true,hw.2]
      simp only [ray,basis,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      simpa using (((hasDerivAt_id' (0:ℝ)).const_add (z 3)).mul_const (w z))
    · unfold correction
      simp [h,dx]
  simp [divergence,value]

theorem corrected {b : Body} {f : Vec} {s : ℝ} (h : Equations b z f s)
    (hw : Across w) : Equations (adjust b w) z f (s - w z) := by
  refine ⟨⟨h.potential,h.velocity,h.deform,h.m,h.p,?_,?_⟩,h.density,h.shear,h.volume,
    h.continuity,h.impulse,?_,h.kinematics⟩
  · rw [thermal_eq]
    exact fun k => (h.u k).sub (diff hw k)
  · rw [energy_eq]
    exact fun k => (h.e k).sub (diff hw k)
  · rw [energy_eq,←h.energy,←rate hw z]
    unfold divergence
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    exact ((along ((h.e k).sub (diff hw k)) k).unique
      ((along (h.e k) k).sub (along (diff hw k) k)))

variable {I : Type} [Fintype I] (K : I → I → ℝ) (m : Mixture I)

def net (i : I) : Scalar := fun x =>
  PhaseDrag.lap (fun a b => (x 1)^2 * K a b) (fun j => (m.phase j).θ x) i

def attach : Mixture I where
  phase i := adjust (m.phase i) (net K m i)
  exchange x i j := m.exchange x i j + (x 1)^2 * K i j
  resistance := m.resistance

theorem across (h : ∀ j, Across (m.phase j).θ) (i : I) : Across (net K m i) := by
  constructor
  · intro z
    apply DifferentiableAt.sum (u := univ)
    intro j _
    exact (((differentiableAt_apply (1 : Slot) z).pow 2).mul_const (K i j)).mul
      (((h i).1 z).sub ((h j).1 z))
  · intro x s
    have a : ray 3 x s 1 = x 1 := by simp +decide [ray,basis,Pi.single_apply]
    simp only [net,PhaseDrag.lap,a,fun j => (h j).2 x s]

theorem source (x : X) (i : I) :
    energySource (attach K m) x i = energySource m x i - net K m i x := by
  simp only [energySource,net,PhaseDrag.lap,velocities,attach,adjust,
    add_mul,sum_add_distrib,sub_add_eq_sub_sub]
  rfl

theorem system (hk : PhaseDrag.Law K) (a : ∀ i, Across (m.phase i).θ) (h : System m z) :
    System (attach K m) z := by
  refine ⟨h.pairs,⟨fun i j => ?_,fun i j => ?_⟩,fun i => ?_⟩
  · exact congrArg₂ (· + ·) (h.exchange.1 i j) (congrArg ((z 1)^2 * ·) (hk.1 i j))
  · exact add_nonneg (h.exchange.2 i j) (mul_nonneg (sq_nonneg _) (hk.2 i j))
  · rw [source]
    exact corrected (h.eqs i) (across K m a i)

theorem cancels (hk : PhaseDrag.Symm K) (k : Slot) (x : X) :
    (∑ i, correction (net K m i) k x) = 0 := by
  by_cases e : k = 3
  · simp only [correction,e,if_true,←mul_sum,net]
    rw [PhaseDrag.balanced_force (fun a b => congrArg ((x 1)^2 * ·) (hk a b)),mul_zero]
  · simp [correction,e]

theorem current_eq (hk : PhaseDrag.Symm K) : current (attach K m) = current m := by
  funext k x
  simp only [current,attach,thermal_eq,Pi.sub_apply,sum_sub_distrib,cancels K m hk,sub_zero]

theorem totals (hk : PhaseDrag.Symm K) (k : Slot) (x : X) :
    (∑ i, total ((attach K m).phase i) k x) = ∑ i, total (m.phase i) k x := by
  simp only [attach,energy_eq,Pi.sub_apply,sum_sub_distrib,cancels K m hk,sub_zero]

theorem smooth (hk : PhaseDrag.Law K) (a : ∀ i, Across (m.phase i).θ) (h : Smooth m) :
    Smooth (attach K m) :=
  ⟨fun z => system K m hk a (h.system z),h.comp,h.heat,h.viscosity⟩

theorem at_seam (i : I) (hz : z 1 = 0) :
    ((attach K m).phase i).q z = (m.phase i).q z := by
  funext a
  simp [attach,adjust,correction,net,PhaseDrag.lap,hz]

theorem unchanged (i : I) (hz : z 1 = 0) :
    state ((attach K m).phase i) z = state (m.phase i) z := by
  unfold state
  rw [at_seam K m i hz]
  rfl

theorem gas {g : StiffPhase.EOS} {a : NormalTrace.State Axis}
    (i : I) (hz : z 1 = 0) (h : Gas g (m.phase i) z a) :
    Gas g ((attach K m).phase i) z a :=
  ⟨h.fluid,h.density,h.velocity,h.pressure,h.energy,h.unloaded,h.inviscid,
    (at_seam K m i hz).trans h.adiabatic⟩

theorem joint {l r : Mixture I} {ν : Vec} {D c s j : ℝ}
    (i : I) (hz : z 1 = 0) (h : Joint (l.phase i) (r.phase i) z ν D c s j) :
    Joint ((attach K l).phase i) ((attach K r).phase i) z ν D c s j := by
  cases h with
  | pass a b => exact Joint.pass (by rw [unchanged K l i hz,unchanged K r i hz,a]) b
  | front a b t => exact Joint.front (gas K l i hz a) (gas K r i hz b) t
  | surface a b p d t =>
    exact Joint.surface ((unchanged K l i hz).trans a) ((unchanged K r i hz).trans b) p d t

def lifted {n : ℕ} (c : Column I n) : Column I n :=
  ⟨c.B,fun i => ⟨(c.T i).h, attach K (c.T i).m⟩,c.J⟩

theorem preserved (hk : PhaseDrag.Symm K) {n : ℕ} (c : Column I n) :
    ledger (lifted K c) = ledger c := by
  simp only [ledger,start,finish,front,back,sides,field,lifted,current_eq K _ hk]
  rfl

section Connected
variable (f : Profile) (p : Params) (B u : ℝ) (A : Label → Label → ℝ)

theorem temperature (s : Bool) (i : Label) : Across ((side f p B u s).phase i).θ := by
  have fixed (k : Slot) (h : k ≠ 3) (x : X) (d : ℝ) : ray 3 x d k = x k := by
    simp [ray,basis,Pi.single_apply,h]
  have t := fixed 0 (by decide)
  have a := fixed 1 (by decide)
  have b := fixed 2 (by decide)
  rcases i with _|(_|(j|j))
  · let r := if s then Crossing.down p else Crossing.up p
    change Across (Crossing.temp f p r)
    constructor
    · intro x
      unfold Crossing.temp Crossing.density
      have e : DifferentiableAt ℝ (fun z : X => f.u (z 2)) x :=
        (f.smooth.differentiable (by norm_num) _).comp x (differentiableAt_apply _ x)
      have d := Crossing.divide x r.m (e.pow 2) (pow_pos (f.pos (x 2)) 2).ne'
      exact Crossing.divide x r.p (d.const_mul (p.γ-1))
        (mul_pos (sub_pos.mpr p.exponent) (Crossing.rho_pos f r x)).ne'
    · intro x d
      simp only [Crossing.temp,Crossing.density,b]
  · change Across (fun x => 2 - 1 * ((x 1)^2 / 2 + (if s then 1 else 0) * x 1))
    exact ⟨by fun_prop,fun x d => by simp only [a]⟩
  · change Across Relax.temperature
    unfold Relax.temperature
    exact ⟨by fun_prop,fun x d => by simp only [t]⟩
  · change Across (fun x => 1 + Shear.split B u j * x 0)
    exact ⟨by fun_prop,fun x d => by simp only [t]⟩

def column := lifted A (Coexist.column f p B u)

theorem event (y : Vec) :
    Event (box 0) (tile (attach A (side f p B u false)) (-1) 0)
      (tile (attach A (side f p B u true)) 0 0) (Coexist.interface f p) y := by
  obtain ⟨x,ν,D,d,c,s,j,h,n,l,r,e,a,b,g⟩ := Coexist.event f p B u y
  have h0 : x 1 = 0 := by
    rw [←l.location]
    have h1 : point (box 0) 1 y (0 : Axis).succ = 1 := Fin.insertNth_apply_same _ _ _
    change (warp (0:Axis).succ (shift (-1) 0) (point (box 0) 1 y)) (0:Axis).succ = 0
    change point (box 0) 1 y 1 = 1 at h1
    simp [warp,shift,basis,h1]
  exact ⟨x,ν,D,d,c,s,j,h,n,⟨l.location,l.spatial,l.temporal⟩,
    ⟨r.location,r.spatial,r.temporal⟩,fun i => joint A i h0 (e i),a,b,g⟩

theorem valid (hk : PhaseDrag.Law A) (hu : u ∈ Set.Icc 0 B) :
    Valid (column f p B u A) := by
  have sm (s : Bool) := smooth A _ hk (temperature f p B u s) (Coexist.smooth f p hu s)
  constructor
  · intro i
    fin_cases i
    · exact regular (sm false) 0 (-1) 0
    · exact regular (sm true) 0 0 0
  · intro i
    have ii : i = 0 := Subsingleton.elim _ _
    subst i
    have a := cap_integrable (sm false) 0 0 1
    have b := cap_integrable (sm true) 0 0 0
    have old := (Coexist.valid f p hu).seams 0
    simp only [Pi.one_apply,Pi.zero_apply,neg_zero] at a b
    exact ⟨Filter.Eventually.of_forall (event f p B u A),a,b,
      old.reversible,old.front,old.friction⟩

def observe : Coexist.Observation where
  thermalFlux s := current (attach A (side f p B u s))
  totalFlux s k x := ∑ i, total ((attach A (side f p B u s)).phase i) k x
  impulse s a k x := ∑ i, momentum ((attach A (side f p B u s)).phase i) a k x
  material s i := mass ((attach A (side f p B u s)).phase i)
  speed s i := ((attach A (side f p B u s)).phase i).v
  deformation s i := ((attach A (side f p B u s)).phase i).F
  dragRate s := drag (attach A (side f p B u s))
  surface := Coexist.interface f p

theorem observed (hk : PhaseDrag.Symm A) :
    observe f p B u A = Coexist.observe f p B u := by
  simp only [observe,Coexist.observe,current_eq A _ hk,totals A _ hk]
  rfl

theorem identical (hk : PhaseDrag.Symm A) (v : ℝ) :
    observe f p B u A = observe f p B v A := by
  rw [observed _ _ _ _ _ hk,observed _ _ _ _ _ hk,Coexist.identical f p B u v]

theorem positive (hk : PhaseDrag.Law A) (hu : u ∈ Set.Ioo 0 B) :
    Valid (column f p B u A) ∧ Closed (ledger (column f p B u A)) ∧
    (∀ i, 0 < heats (ledger (column f p B u A)) i) := by
  refine ⟨valid f p B u A hk ⟨hu.1.le,hu.2.le⟩,?_⟩
  rw [column,preserved A hk.1]
  exact (Coexist.all_positive f p hu).2

def solid : Label := .inr (.inr (.inr true))
def cold : Label := .inr (.inr (.inl false))

/-- A directly active link, on either side of the shock. -/
theorem transfer (s : Bool) (x : X) (ht : 0 ≤ x 0) (hx : x 1 ≠ 0)
    (ha : 0 < A solid cold) (h : u < B) :
    let m := attach A (side f p B u s)
    0 < m.exchange x solid cold * ((m.phase solid).θ x - (m.phase cold).θ x) := by
  intro m
  have d : 0 < (x 1)^2 * A solid cold := mul_pos (sq_pos_of_ne_zero hx) ha
  change 0 < (0 + (x 1)^2 * A solid cold) *
    ((1 + (B-u) * x 0) - (1 - Real.exp (-2 * x 0) / 2))
  rw [zero_add]
  exact mul_pos d (by linarith only [mul_nonneg (sub_nonneg.mpr h.le) ht,Real.exp_pos (-2 * x 0)])

/-- Any strictly positive base network gives all-to-all thermal exchange
outside the seam, even between the gas and deforming solid. -/
theorem complete (s : Bool) (x : X) (hx : x 1 ≠ 0)
    (ha : ∀ i j, 0 < A i j) (h : u ∈ Set.Icc 0 B) (i j : Label) :
    0 < (attach A (side f p B u s)).exchange x i j :=
  add_pos_of_nonneg_of_pos (((Coexist.smooth f p h s).system x).exchange.2 i j)
    (mul_pos (sq_pos_of_ne_zero hx) (ha i j))

/-- The thermometer is on the co-moving fluid on the right. -/
def reading (x : X) := ((attach A (side f p B u true)).phase Probe.location).θ x

theorem minimax (hk : PhaseDrag.Law A) {z : X} {l r δ : ℝ} (ht : 0 < z 0)
    (hl : 0 < l) (hr : r < B) (h : l ≤ r) (hd : 0 ≤ δ) (R : ℝ) :
    (∃ estimate : Coexist.Observation → ℝ → Fin 5 → ℝ, ∀ v ∈ Set.Icc l r, ∀ y,
      |y - reading f p B v A z| ≤ δ → ∀ i,
      |estimate (observe f p B v A) y i - heats (ledger (column f p B v A)) i| ≤ R) ↔
    min (r-l) (2*δ / z 0) ≤ R := by
  simp only [observed _ _ _ _ A hk.1,column,preserved A hk.1]
  exact Probe.minimax f p ht hl hr h hd R

theorem invisible (hk : PhaseDrag.Law A) (hu : u ∈ Set.Ioo 0 B)
    (S : Finset ℝ) (ω ε : ℝ) (h : 0 < ε) :
    ∃ g : Profile, Valid (column g p B u A) ∧ Closed (ledger (column g p B u A)) ∧
      (∀ i, 0 < heats (ledger (column g p B u A)) i) ∧
      heats (ledger (column g p B u A)) = Mirror.amounts p B u ∧
      (∀ x : X, x 2 = Mirror.mid →
        Crossing.curlZ ((attach A (side g p B u false)).phase (.inl ())) x = ω) ∧
      (∀ x : X, x 2 ∈ insert Mirror.mid S → Crossing.heat g p 0 x = Crossing.heat Crossing.flat p 0 x) ∧
      ∀ x, |Crossing.heat g p 0 x - Crossing.heat Crossing.flat p 0 x| < ε := by
  obtain ⟨g,_,_,_,a,b,c,d⟩ := Mirror.invisible p hu S ω ε h
  obtain ⟨v,e,j⟩ := positive g p B u A hk hu
  refine ⟨g,v,e,j,?_,b,c,d⟩
  rw [column,preserved A hk.1]
  exact a.trans (Mirror.exact_five p B u (fun _ => by norm_num [Crossing.flat]))

/-- Every phase, including the shocked gas, has a nonzero heat
transfer with some other phase away from the seam. -/
theorem active (s : Bool) (x : X) (ht : 0 ≤ x 0) (hx : x 1 ≠ 0)
    (ha : ∀ i j, 0 < A i j) (h : u ∈ Set.Ioo 0 B) (i : Label) :
    let m := attach A (side f p B u s)
    ∃ j, m.exchange x i j * ((m.phase i).θ x - (m.phase j).θ x) ≠ 0 := by
  intro m
  have coeff (a b : Label) : 0 < m.exchange x a b :=
    complete f p B u A s x hx ha ⟨h.1.le,h.2.le⟩ a b
  have d : (m.phase solid).θ x ≠ (m.phase cold).θ x := by
    have q := transfer f p B u A s x ht hx (ha _ _) h.2
    intro e
    change 0 < m.exchange x solid cold * ((m.phase solid).θ x - (m.phase cold).θ x) at q
    rw [e,sub_self,mul_zero] at q
    exact lt_irrefl _ q
  by_cases hi : (m.phase i).θ x = (m.phase solid).θ x
  · exact ⟨cold,mul_ne_zero (coeff _ _).ne' (sub_ne_zero.mpr (hi ▸ d))⟩
  · exact ⟨solid,mul_ne_zero (coeff _ _).ne' (sub_ne_zero.mpr hi)⟩

/-- At a fixed point prescribe any positive transfer from the solid to
the colder relaxation phase. No change to any measured aggregate current,
any of the five heat integrals or any of the phase temperatures is needed. -/
theorem hidden_transfer (s : Bool) (x : X) (ht : 0 ≤ x 0) (hx : x 1 ≠ 0)
    (hu : u ∈ Set.Ioo 0 B) {q : ℝ} (hq : 0 < q) :
    ∃ H : Label → Label → ℝ, PhaseDrag.Law H ∧ (∀ i j, 0 < H i j) ∧
      Valid (column f p B u H) ∧ Closed (ledger (column f p B u H)) ∧
      (∀ i, 0 < heats (ledger (column f p B u H)) i) ∧
      ledger (column f p B u H) = Coexist.result f p B u ∧
      observe f p B u H = Coexist.observe f p B u ∧
      (∀ r i, ((attach H (side f p B u r)).phase i).θ = ((side f p B u r).phase i).θ) ∧
      let m := attach H (side f p B u s)
      m.exchange x solid cold * ((m.phase solid).θ x - (m.phase cold).θ x) = q := by
  let d := (1 + (B-u) * x 0) - (1 - Real.exp (-2 * x 0) / 2)
  have hd : 0 < d := by
    unfold d
    linarith only [mul_nonneg (sub_nonneg.mpr hu.2.le) ht,Real.exp_pos (-2 * x 0)]
  let H := fun _ _ : Label => q / ((x 1)^2 * d)
  have he : ∀ i j, 0 < H i j := fun _ _ => div_pos hq (mul_pos (sq_pos_of_ne_zero hx) hd)
  have law : PhaseDrag.Law H := ⟨fun _ _ => rfl,fun i j => (he i j).le⟩
  obtain ⟨ok,cl,pos⟩ := positive f p B u H law hu
  refine ⟨H,law,he,ok,cl,pos,preserved H law.1 _,observed f p B u H law.1,fun _ _ => rfl,?_⟩
  change (0 + (x 1)^2 * (q / ((x 1)^2 * d))) * d = q
  rw [zero_add,mul_comm _ (q / _),mul_assoc,div_mul_cancel₀ _ (mul_pos (sq_pos_of_ne_zero hx) hd).ne']

end Connected
end Kasumi.Coupled.Exchange
#print axioms Kasumi.Coupled.Exchange.thermal_eq
#print axioms Kasumi.Coupled.Exchange.energy_eq
#print axioms Kasumi.Coupled.Exchange.diff
#print axioms Kasumi.Coupled.Exchange.rate
#print axioms Kasumi.Coupled.Exchange.corrected
#print axioms Kasumi.Coupled.Exchange.across
#print axioms Kasumi.Coupled.Exchange.source
#print axioms Kasumi.Coupled.Exchange.system
#print axioms Kasumi.Coupled.Exchange.cancels
#print axioms Kasumi.Coupled.Exchange.current_eq
#print axioms Kasumi.Coupled.Exchange.totals
#print axioms Kasumi.Coupled.Exchange.smooth
#print axioms Kasumi.Coupled.Exchange.at_seam
#print axioms Kasumi.Coupled.Exchange.unchanged
#print axioms Kasumi.Coupled.Exchange.gas
#print axioms Kasumi.Coupled.Exchange.joint
#print axioms Kasumi.Coupled.Exchange.preserved
#print axioms Kasumi.Coupled.Exchange.temperature
#print axioms Kasumi.Coupled.Exchange.event
#print axioms Kasumi.Coupled.Exchange.valid
#print axioms Kasumi.Coupled.Exchange.observed
#print axioms Kasumi.Coupled.Exchange.identical
#print axioms Kasumi.Coupled.Exchange.positive
#print axioms Kasumi.Coupled.Exchange.transfer
#print axioms Kasumi.Coupled.Exchange.complete
#print axioms Kasumi.Coupled.Exchange.minimax
#print axioms Kasumi.Coupled.Exchange.invisible
#print axioms Kasumi.Coupled.Exchange.active
#print axioms Kasumi.Coupled.Exchange.hidden_transfer
