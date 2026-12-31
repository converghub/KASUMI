import selection_uniform
import selection_weak_entropy

/-! Seventeen distributional equations for every constituent, with
separate momentum and total-energy pairings, all sheet laws and two
independent continuous carrier energies. The reduction to a scalar weak
problem is an equivalence for a prescribed mechanical background. -/
noncomputable section

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset Onset.Entropy

variable {C E : Type*} [Fintype C] [MeasurableSpace E] {φ : Scalar}
  {g : Geometry C E} {A P : C → Current} {B : Current} {f : C → Scalar} {J : Scalar}

/-- Subtract a background energy equation. Cancellation of the moving
sheet is proved from the common increment over all phase cells. -/
theorem subtract_background (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c)
    (cells : ∀ c, MeasurableSet (g.cell c))
    (ha : TestedIdentity g φ A f) (hp : TestedIdentity g φ P (fun c x => f c x + J x))
    (e : ∀ c k x, P c k x = A c k x + B k x)
    (hi : ∀ k, Integrable (fun x => B k x * dx k φ x) volume)
    (hj : Integrable (fun x => J x * φ x) volume) :
    AmbientBalance φ B J := by
  have d (c : C) (k : Slot) :
      (∫ x in g.cell c, P c k x * dx k φ x) =
      (∫ x in g.cell c, A c k x * dx k φ x) + ∫ x in g.cell c, B k x * dx k φ x := by
    simp only [e,add_mul]
    exact integral_add (ha.flux c k) (hi k).restrict
  have u : g.action φ P = g.action φ A - (∑ k, ∫ x, B k x * dx k φ x) := by
    simp only [Geometry.action,d,Finset.sum_add_distrib,neg_add,sub_eq_add_neg]
    rw [Finset.sum_comm (f := fun c k => ∫ x in g.cell c, B k x * dx k φ x)]
    simp_rw [integral_over_cells cover cells (hi _)]
  have h (c : C) : (∫ x in g.cell c, (f c x+J x)*φ x) =
      (∫ x in g.cell c, f c x * φ x) + ∫ x in g.cell c, J x * φ x := by
    simp only [add_mul]
    exact integral_add (ha.bulk c) hj.restrict
  have k : g.body φ (fun c x => f c x+J x) = g.body φ f + ∫ x, J x * φ x := by
    simp only [Geometry.body,h,Finset.sum_add_distrib,integral_over_cells cover cells hj]
  have hh := hp.identity
  rw [u,ha.identity,k,ambient_jump g e] at hh
  exact ⟨hi,hj,by linarith only [hh]⟩

theorem overlay_iff (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c)
    (cells : ∀ c, MeasurableSet (g.cell c))
    (ha : ∀ φ, Test univ φ → TestedIdentity g φ A f)
    (e : ∀ c k x, P c k x = A c k x + Carrier.stream b U k x * w x)
    (hw : Continuous w) (hj : Continuous J) :
    (∀ φ, Test univ φ → TestedIdentity g φ P (fun c x => f c x + J x)) ↔
      WeakTransport b U w J := by
  constructor
  · intro h ψ t
    have i (k : Slot) : Integrable (fun x => Carrier.stream b U k x * w x * dx k ψ x) volume :=
      pairing_integrable ((Carrier.stream_regular b U k).continuous.mul hw)
        (dx_cont t.smooth k) (t.compact.fderiv_apply ℝ _)
    have j := pairing_integrable hj t.smooth.continuous t.compact
    have p := (subtract_background cover cells (ha ψ t) (h ψ t) e i j).identity
    have a : (fun x => ∑ k, Carrier.stream b U k x * w x * dx k ψ x) =
        fun x => w x * Carrier.rate b U ψ x := by
      funext x
      rw [← Carrier.stream_product,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have u : Integrable (fun x => w x * Carrier.rate b U ψ x) volume := by
      rw [← a]
      exact integrable_finset_sum _ fun k _ => i k
    rw [← integral_finset_sum _ (fun k _ => i k),a] at p
    rw [integral_add u j,← p,add_neg_cancel]
  exact fun h _ t => ambient_overlay cover cells (ha _ t) (ambient_transport t hw hj h) e

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset Onset.Entropy

variable {C E I : Type*} [Fintype C] [Fintype I] [MeasurableSpace E] {φ : Scalar}
  {p z : Flow C E I} {l h i : I} {J : Scalar} {F : Response}

section Change
variable {g : Geometry C E} {A : C → Current} {f q : C → Scalar}

theorem tested_change (ha : TestedIdentity g φ A f)
    (h : ∀ c, f c =ᵐ[volume.restrict (g.cell c)] q c) :
    TestedIdentity g φ A q := by
  have u (c : C) : (fun x => f c x * φ x) =ᵐ[volume.restrict (g.cell c)]
      (fun x => q c x * φ x) :=
    (h c).mono fun x hx => congrArg (· * φ x) hx
  refine ⟨?_,fun c => (ha.bulk c).congr (u c),ha.area,ha.flux⟩
  rw [ha.identity,Geometry.body,Geometry.body]
  exact congrArg (· + _) (Finset.sum_congr rfl fun c _ => integral_congr_ae (u c))

theorem tested_of_volume (hv : Variation g) (t : Test g.zone φ) (ha : Smooth A)
    (h : ∀ c, divergence (A c) =ᵐ[volume.restrict (g.cell c)] q c) :
    TestedIdentity g φ A q := by
  obtain ⟨u,j,k,r⟩ := local_form hv t (J := A) fun c k _ _ => (ha c k).contDiffAt
  exact tested_change ⟨u,j,k,r⟩ h

end Change

def EnergyRows (p : Flow C E I) (i : I) (φ : Scalar) :=
  TestedIdentity p.geo φ (p.current i Bulk.Field.total) (fun c x => p.input c x i)

structure ComponentRows (p : Flow C E I) (i : I) (φ : Scalar) : Prop where
  mass : TestedIdentity p.geo φ (p.current i Bulk.Field.mass) (fun _ _ => 0)
  momentum : ∀ j, TestedIdentity p.geo φ (p.current i (fun f => f.momentum j))
    (fun c x => actionAt (p.transfer c x) i j)
  energy : EnergyRows p i φ
  piola : ∀ a, TestedIdentity p.geo φ (p.current i (fun f => f.column a)) (fun _ _ => 0)
  evolution : ∀ j a, TestedIdentity p.geo φ (p.current i (fun f => f.evolution j a)) (fun _ _ => 0)

theorem background_rows (s : Solution p) (t : Test p.geo.zone φ) (i : I) :
    ComponentRows p i φ where
  mass := tested_of_volume s.geometry t (s.regular.mass i) fun c =>
    (s.interior c).mono fun _ hx => (hx.laws i).mass
  momentum j := tested_of_volume s.geometry t (s.regular.momentum i j) fun c =>
    (s.interior c).mono fun _ hx => (hx.laws i).momentum j
  energy := tested_of_volume s.geometry t (s.regular.energy i) fun c =>
    (s.interior c).mono fun _ hx => (hx.laws i).energy
  piola a := tested_of_volume s.geometry t (s.regular.piola i a) fun c =>
    (s.interior c).mono fun _ hx => (hx.laws i).piola a
  evolution j a := tested_of_volume s.geometry t (s.regular.evolution i j a) fun c =>
    (s.interior c).mono fun _ hx => (hx.laws i).evolution j a

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset Onset.Entropy

variable {C E I : Type*} [Fintype C] [Fintype I] [MeasurableSpace E] {φ : Scalar}
  {p z : Flow C E I} {l h i : I} {J : Scalar} {F : Response}

def EnergyTest (p : Flow C E I) (i : I) (w J : Scalar) :=
  ∀ φ, Test univ φ → TestedIdentity p.geo φ
    (fun c => (Carrier.addE w (p.field c i)).total)
    (fun c x => p.input c x i + J x)

structure Ambient (p : Flow C E I) : Prop where
  solution : Solution p
  zone : p.geo.zone = univ
  cells : ∀ c, MeasurableSet (p.geo.cell c)

theorem energy_iff (d : Carrier.Pair p l h b U) (a : Ambient p) (hi : i=l ∨ i=h)
    (hw : Continuous w) (hj : Continuous J) :
    EnergyTest p i w J ↔ WeakTransport b U w J := by
  have cover := a.solution.cover
  rw [a.zone,Measure.restrict_univ] at cover
  have eq (c k x) : (Carrier.addE w (p.field c i)).total k x =
      p.current i Bulk.Field.total c k x + Carrier.stream b U k x * w x := by
    rw [Carrier.total_eq,Carrier.stream_eq d c hi]
    rfl
  exact overlay_iff cover a.cells
    (fun _ t => (background_rows a.solution (by rwa [a.zone]) i).energy) eq hw hj

def coupledPower (b : ℝ) (F : Response) (u v : Scalar) (x : X) :=
  F x (Ignition.base b x+u x) (Ignition.base b x+v x)

structure PairEquations (p : Flow C E I) (l h : I) (b : ℝ) (F : Response) (u v : Scalar) : Prop where
  cold : Continuous u
  hot : Continuous v
  initial : ∀ x, x 0 = 0 → u x = 0 ∧ v x = 1
  plus : EnergyTest p l u (coupledPower b F u v)
  minus : EnergyTest p h v (fun x => -coupledPower b F u v x)

theorem power_cont (b : ℝ) (hf : ContinuousLaw F) (hw : Continuous w) (hv : Continuous v) :
    Continuous (coupledPower b F w v) := by
  have h : Continuous (Ignition.base b) := continuous_const.add
    (continuous_const.mul (continuous_apply 0))
  exact hf.comp (continuous_id.prodMk ((h.add hw).prodMk (h.add hv)))

theorem opposite_pair (d : Carrier.Pair p l h b U) (a : Ambient p)
    (hf : ContinuousLaw F) (s : PairEquations p l h b F w v) :
    v = fun x => 1-w x := by
  have hj := power_cont b hf s.cold s.hot
  have u := (transport_iff b U s.cold hj).mp
    ((energy_iff d a (.inl rfl) s.cold hj).mp s.plus)
  have z := (transport_iff b U s.hot hj.neg).mp
    ((energy_iff d a (.inr rfl) s.hot hj.neg).mp s.minus)
  funext x
  let j (r : ℝ) := w (Ignition.line b U x r)+v (Ignition.line b U x r)
  have h₀ (r : ℝ) : HasDerivAt j 0 r :=
    ((u x r).add (z x r)).congr_deriv (add_neg_cancel _)
  have h₁ := is_const_of_deriv_eq_zero (fun r => (h₀ r).differentiableAt)
    (fun r => (h₀ r).deriv) (x 0) 0
  obtain ⟨hu,hv⟩ := s.initial _ (Ignition.clock b U x 0)
  unfold j at h₁
  rw [Ignition.here,hu,hv] at h₁
  linarith only [h₁]

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset Onset.Entropy

variable {C E I : Type*} [Fintype C] [Fintype I] [MeasurableSpace E] {φ : Scalar}
  {p z : Flow C E I} {l h i : I} {J : Scalar} {F : Response}

theorem pair_iff (d : Carrier.Pair p l h b U) (a : Ambient p)
    (hf : ContinuousLaw F) :
    PairEquations p l h b F w v ↔ WeakIVP b U F w ∧ v = fun x => 1-w x := by
  constructor
  · intro s
    have e := opposite_pair d a hf s
    subst v
    exact ⟨⟨s.cold,fun _ hx => (s.initial _ hx).1,
      (energy_iff d a (.inl rfl) s.cold (applied_continuous b hf s.cold)).mp s.plus⟩,rfl⟩
  rintro ⟨hw,rfl⟩
  have hj := applied_continuous b hf hw.1
  have hv : Continuous (fun x => 1-w x) := continuous_const.sub hw.1
  refine ⟨hw.1,hv,fun x hx => ⟨hw.2.1 x hx,by rw [hw.2.1 x hx,sub_zero]⟩,
    (energy_iff d a (.inl rfl) hw.1 hj).mpr hw.2.2,
    (energy_iff d a (.inr rfl) hv hj.neg).mpr ((transport_iff _ _ hv hj.neg).mpr ?_)⟩
  intro x t
  exact (((weak_iff hf).mp hw).2.2 x t).const_sub 1

theorem pair_unique (d : Carrier.Pair p l h b U) (a : Ambient p)
    (hf : ContinuousLaw F) (hr : Regular F) {w' v' : Scalar}
    (s : PairEquations p l h b F w v) (e : PairEquations p l h b F w' v') :
    w = w' ∧ v = v' := by
  obtain ⟨hw,rfl⟩ := (pair_iff d a hf).mp s
  obtain ⟨hk,rfl⟩ := (pair_iff d a hf).mp e
  rw [weak_unique hf hr hw hk]
  exact ⟨rfl,rfl⟩

theorem pair_solution (d : Carrier.Pair p l h b U) (a : Ambient p)
    (hf : ContinuousLaw F) (hr : Regular F) (hw : WeakIVP b U F w) :
    ∃! s : Scalar × Scalar, PairEquations p l h b F s.1 s.2 := by
  have hh := (pair_iff d a hf (v := fun x => 1-w x)).mpr ⟨hw,rfl⟩
  exact ⟨(w,fun x => 1-w x),hh,fun _ hk => Prod.ext (pair_unique d a hf hr hk hh).1
    (pair_unique d a hf hr hk hh).2⟩

theorem pair_classification (d : Carrier.Pair p l h b U) (a : Ambient p) :
    PairEquations p l h b (Trigger.law b U Q 0) w v ↔
    (∃! e : Delays, Valid e ∧ w = both b U Q e) ∧ v = fun x => 1-w x := by
  rw [pair_iff d a (Trigger.law_continuous _ _ _ _)]
  exact and_congr_left fun _ => ⟨both_complete,fun ⟨_,⟨he,hw⟩,_⟩ => hw.symm ▸ both_weak _ _ _ he⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset Onset.Entropy

variable {C E I : Type*} [Fintype C] [Fintype I] [MeasurableSpace E] {φ : Scalar}
  {p z : Flow C E I} {l h i : I} {J : Scalar} {F : Response}

variable [DecidableEq I]

omit [Fintype I] in
theorem cold_energy (d : Carrier.Pair p l h b U) (s : EnergyTest p l w J) (t : Test univ φ) :
    EnergyRows (Carrier.shift p l h w J) l φ := by
  have e : Carrier.increment l h w l = w := by funext y; simp [Carrier.increment,d.apart]
  change TestedIdentity p.geo φ (fun c => (Carrier.addE (Carrier.increment l h w l) (p.field c l)).total)
    (fun c x => p.input c x l + Carrier.supply l h J l x)
  rw [e]
  simpa [Carrier.supply,d.apart] using s φ t

omit [Fintype I] in
theorem hot_energy (d : Carrier.Pair p l h b U)
    (s : EnergyTest p h (fun x => 1-w x) (fun x => -J x)) (t : Test univ φ) :
    EnergyRows (Carrier.shift p l h w J) h φ := by
  have e : Carrier.increment l h w h = fun x => 1-w x := by
    funext y; simp [Carrier.increment,d.apart.symm]
  change TestedIdentity p.geo φ (fun c => (Carrier.addE (Carrier.increment l h w h) (p.field c h)).total)
    (fun c x => p.input c x h + Carrier.supply l h J h x)
  rw [e]
  simpa [Carrier.supply,d.apart.symm] using s φ t

theorem shifted_rows (d : Carrier.Pair p l h b U) (a : Ambient p) (hf : ContinuousLaw F)
    (hw : WeakIVP b U F w) (t : Test univ φ) (i : I) :
    ComponentRows (Carrier.shift p l h w (applied b F w)) i φ := by
  have r := background_rows a.solution (φ := φ) (by rwa [a.zone]) i
  refine ⟨r.mass,r.momentum,?_,r.piola,r.evolution⟩
  have s := (pair_iff d a hf (v := fun x => 1-w x)).mpr ⟨hw,rfl⟩
  by_cases hl : i=l
  · subst i
    exact cold_energy d (J := applied b F w) s.plus t
  by_cases hh : i=h
  · subst i
    exact hot_energy d (J := applied b F w) s.minus t
  have hu := fun c => Carrier.unchanged p w (applied b F w) c hl hh
  change TestedIdentity p.geo φ (fun c => ((Carrier.shift p l h w (applied b F w)).field c i).total)
    (fun c x => (Carrier.shift p l h w (applied b F w)).input c x i)
  simp only [(hu _).1,(hu _).2.2]
  exact r.energy

theorem shifted_transmission (d : Carrier.Pair p l h b U) (a : Solution p) (w J : Scalar) :
    ∀ᵐ y ∂p.geo.surface, ∀ i, ((Carrier.shift p l h w J).face y i).Laws :=
  a.transmission.mono fun _ hy i => Carrier.transmission d w J (hy i)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset Onset.Entropy

variable {C E I : Type*} [Fintype C] [Fintype I] [MeasurableSpace E] {φ : Scalar}
  {p z : Flow C E I} {l h i : I} {J : Scalar} {F : Response}

variable [DecidableEq I]

def change (l h : I) (w v : Scalar) (i : I) (x : X) :=
  (if i = l then w x else 0) + (if i = h then v x else 0)

/-- The two carrier energies are independent unknowns. -/
def joint (p : Flow C E I) (l h : I) (b : ℝ) (F : Response) (w v : Scalar) : Flow C E I :=
  {p with
    field := fun c i => Carrier.addE (change l h w v i) (p.field c i)
    entropy := fun c i x => if i = l ∨ i = h then
      Real.log ((p.field c i).e x + change l h w v i x) else p.entropy c i x
    input := fun c x i => p.input c x i + Carrier.supply l h (coupledPower b F w v) i x}

omit [Fintype I] [Fintype C] in
theorem joint_shift (p : Flow C E I) (l h : I) (b : ℝ) (F : Response) (w : Scalar) :
    joint p l h b F w (fun x => 1-w x) = Carrier.shift p l h w (applied b F w) := rfl

omit [Fintype I] in
theorem joint_energy (d : Carrier.Pair p l h b U)
    (k : ∀ φ, Test univ φ → ∀ i, EnergyRows (joint p l h b F w v) i φ)
    (hw : Continuous w) (hv : Continuous v) (hi : ∀ x, x 0 = 0 → w x = 0 ∧ v x = 1) :
    PairEquations p l h b F w v := by
  refine ⟨hw,hv,hi,fun φ t => ?_,fun φ t => ?_⟩
  · have e : change l h w v l = w := by funext x; simp [change,d.apart]
    have z := k φ t l
    change TestedIdentity p.geo φ (fun c => (Carrier.addE (change l h w v l) (p.field c l)).total)
      (fun c x => p.input c x l + Carrier.supply l h (coupledPower b F w v) l x) at z
    rw [e] at z
    simpa [Carrier.supply,d.apart] using z
  · have e : change l h w v h = v := by funext x; simp [change,d.apart.symm]
    have z := k φ t h
    change TestedIdentity p.geo φ (fun c => (Carrier.addE (change l h w v h) (p.field c h)).total)
      (fun c x => p.input c x h + Carrier.supply l h (coupledPower b F w v) h x) at z
    rw [e] at z
    simpa [Carrier.supply,d.apart.symm] using z

structure Individual (p : Flow C E I) (l h : I) (b : ℝ) (F : Response) (w v : Scalar) : Prop where
  cold : Continuous w
  hot : Continuous v
  initial : ∀ x, x 0 = 0 → w x = 0 ∧ v x = 1
  rows : ∀ φ, Test univ φ → ∀ i, ComponentRows (joint p l h b F w v) i φ
  faces : ∀ᵐ y ∂p.geo.surface, ∀ i, ((joint p l h b F w v).face y i).Laws

theorem individual_iff (d : Carrier.Pair p l h b U) (a : Ambient p)
    (hf : ContinuousLaw F) :
    Individual p l h b F w v ↔ PairEquations p l h b F w v := by
  constructor
  · exact fun s => joint_energy d (fun _ t i => (s.rows _ t i).energy) s.cold s.hot s.initial
  intro s
  obtain ⟨hw,rfl⟩ := (pair_iff d a hf).mp s
  exact ⟨s.cold,s.hot,s.initial,fun _ t => shifted_rows d a hf hw t,
    shifted_transmission d a.solution _ _⟩

theorem rows_iff (d : Carrier.Pair p l h b U) (a : Ambient p)
    (hf : ContinuousLaw F) :
    Individual p l h b F w v ↔ WeakIVP b U F w ∧ v = fun x => 1-w x :=
  (individual_iff d a hf).trans (pair_iff d a hf)

end Kasumi.Selection

end

#print axioms Kasumi.Selection.subtract_background
#print axioms Kasumi.Selection.overlay_iff
#print axioms Kasumi.Selection.tested_change
#print axioms Kasumi.Selection.tested_of_volume
#print axioms Kasumi.Selection.background_rows
#print axioms Kasumi.Selection.energy_iff
#print axioms Kasumi.Selection.power_cont
#print axioms Kasumi.Selection.opposite_pair
#print axioms Kasumi.Selection.pair_iff
#print axioms Kasumi.Selection.pair_unique
#print axioms Kasumi.Selection.pair_solution
#print axioms Kasumi.Selection.pair_classification
#print axioms Kasumi.Selection.cold_energy
#print axioms Kasumi.Selection.hot_energy
#print axioms Kasumi.Selection.shifted_rows
#print axioms Kasumi.Selection.shifted_transmission
#print axioms Kasumi.Selection.joint_shift
#print axioms Kasumi.Selection.joint_energy
#print axioms Kasumi.Selection.individual_iff
#print axioms Kasumi.Selection.rows_iff
