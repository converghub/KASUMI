import general_link
import carrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! An advected addition to the two sliding constituents makes their
specific energies positive on both half-spaces for all forward times.
Forces, stresses and conductive fluxes are retained. The modified
profile obeys Fourier conduction with a positive conductivity that
also accounts for the extra heat received from the axial network.

This gives new initial temperatures. The original traces and the five
physical heat integrals agree, while the time part of the weak thermal
observable can change. The bulk and surface entropy rates below concern
the two sliding constituents with temperature equal to specific energy. -/
noncomputable section
namespace Kasumi.PositiveSlide
open General General.Axial Coupled MeasureTheory Finset

section Profile

def sliding : Species → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Replace the linear temperature drop by an arctangent. The correction
and its derivative vanish at the sheet. It is constant on the paths of
both sliding components, preserving their local power balance. -/
def offsetEnergy (s : ℝ) (c : Bool) (x : X) :=
  Slide.offset c * (Slide.distance s x - Real.arctan (Slide.distance s x))

def addition (s : ℝ) (c : Bool) (i : Species) : Scalar :=
  if sliding i then offsetEnergy s c else 0

def warm (s : ℝ) (g : Flow Bool Vec Species) : Flow Bool Vec Species :=
  { g with
    field := fun c i => Carrier.addE (addition s c i) (g.field c i)
    entropy := fun c i x => if sliding i then Real.log ((g.field c i).e x + addition s c i x)
      else g.entropy c i x }

def full (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar) :=
  warm (M-q.Q) (linked q M Y Z φ D u k)

theorem unchanged (s : ℝ) (g : Flow Bool Vec Species) (c : Bool) (i : Species)
    (hi : ∀ j : Bool, i ≠ .inl (.inr j)) :
    (warm s g).field c i = g.field c i ∧ (warm s g).entropy c i = g.entropy c i := by
  have h : sliding i = false := by
    rcases i with (_|j)|_
    · rfl
    · exact (hi j rfl).elim
    · rfl
  simp [warm, Carrier.addE, addition, h]

theorem smooth (s : ℝ) (c : Bool) : ContDiff ℝ 1 (offsetEnergy s c) :=
  contDiff_const.mul ((Slide.distance_c1 s).sub (Real.contDiff_arctan.comp (Slide.distance_c1 s)))

theorem regular (s : ℝ) (c : Bool) (i : Species) : ContDiff ℝ 1 (addition s c i) := by
  unfold addition
  split
  · exact smooth s c
  · exact contDiff_const

theorem currents (s : ℝ) {g : Flow Bool Vec Species} (h : RegularCurrents g) :
    RegularCurrents (warm s g) := by
  refine ⟨h.mass,h.momentum,?_,?_,h.piola,h.evolution⟩
  · intro i c j
    change ContDiff ℝ 1 ((Carrier.addE (addition s c i) (g.field c i)).total j)
    rw [Carrier.total_eq]
    exact (h.energy i c j).add ((h.mass i c j).mul (regular s c i))
  · intro i c j
    change ContDiff ℝ 1 ((Carrier.addE (addition s c i) (g.field c i)).thermal j)
    rw [Carrier.thermal_eq]
    exact (h.thermal i c j).add ((h.mass i c j).mul (regular s c i))

theorem offset_rate (s : ℝ) (c : Bool) (x : X) (j : Slot) :
    dx j (offsetEnergy s c) x = Slide.offset c *
      (1 - 1 / (1 + Slide.distance s x ^ 2)) * (basis j 1 - s * basis j 0) := by
  have a := Slide.distance_rate s x j
  have b := (Real.hasDerivAt_arctan _).comp 0 a
  have h := (a.sub b).const_mul (Slide.offset c)
  rw [(along ((smooth s c).differentiable le_rfl x) j).unique h]
  simp only [ray_zero]
  ring

theorem material_derivative (s : ℝ) (c : Bool) (f : Bulk.Field) (x : X) (hv : f.v x 0 = s) :
    (∑ j, f.mass j x * dx j (offsetEnergy s c) x) = 0 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  simp only [Bulk.Field.mass,Fin.cases_zero,Fin.cases_succ,offset_rate,hv]
  simp +decide [basis,Pi.single_apply]
  ring

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

theorem no_heat (c : Bool) (i : Species) (x : X) :
    ∑ j, ((linked q M Y Z φ D u k).field c i).mass j x * dx j (addition (M-q.Q) c i) x = 0 := by
  rcases i with (_|i)|i
  · simp [addition,sliding,dx,Pi.zero_def]
  · exact material_derivative (M-q.Q) c _ x rfl
  · simp [addition,sliding,dx,Pi.zero_def]

theorem sliding_lower (s : ℝ) (c i : Bool) (x : X) (ht : 0 ≤ x 0) :
    1/2 + x 0 < (Slide.field s c i).e x + offsetEnergy s c x := by
  have hw : Slide.drift x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
  have hq : Slide.drift x ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hw 2
  have hc : Slide.offset c * Real.arctan (Slide.distance s x) < 1 := by
    cases c <;> simp [Slide.offset, Slide.sign]
    · linarith only [Real.neg_pi_div_two_lt_arctan (Slide.distance s x),Real.pi_le_four]
    · linarith only [Real.arctan_lt_pi_div_two (Slide.distance s x),Real.pi_le_four]
  simp only [Slide.field,offsetEnergy]
  linarith only [hq,hc]

/-- All eleven components have strictly positive specific energy on the
whole forward half-space, even away from the moving material sheet. -/
theorem positive (c : Bool) (i : Species) (x : X) (ht : 0 ≤ x 0) :
    0 < ((full q M Y Z φ D u k).field c i).e x := by
  rcases i with (⟨⟩|i)|i
  · have h : 0 < Shock.energyScale q c := by
      cases c
      · change 0 < q.up
        rw [q.up_eq]
        norm_num
      · exact q.down_pos
    change 0 < Shock.energyScale q c * ((Shock.profile q Y Z).a x)^2 + 0
    rw [add_zero]
    exact mul_pos h (pow_pos ((Shock.profile q Y Z).pos x) 2)
  · exact (by norm_num : (0:ℝ) < 1/2).trans ((le_add_of_nonneg_right ht).trans_lt
      (sliding_lower (M-q.Q) c i x ht))
  · let a := Hidden.slope (Active.amp (Active.base q M Y Z) φ u)
        (Active.amp (Active.base q M Y Z) φ (D-u)) i
    change 0 < 1 + a^2*x 0 + 0
    positivity

end Profile

section Preservation

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

theorem interior (c : Bool) (x : X) (h : Interior (linked q M Y Z φ D u k) c x) :
    Interior (full q M Y Z φ D u k) c x := by
  refine ⟨fun i => ?_,h.viscosity,h.reaction,h.dissipate,h.energy⟩
  have a := h.laws i
  let g := linked q M Y Z φ D u k
  have reg := regular (M-q.Q) c i
  refine ⟨Carrier.regular_field a.regular reg,a.density,a.mass,a.momentum,?_,a.piola,a.evolution⟩
  change divergence (Carrier.addE (addition (M-q.Q) c i) (g.field c i)).total x = g.input c x i
  rw [Carrier.total_increment (x:=x) (f:=g.field c i) a.regular reg a.mass,
    no_heat q M Y Z φ D u k, add_zero]
  exact a.energy

theorem trace (c : Bool) (i : Species) (x : X) (hx : Slide.distance (M-q.Q) x = 0) :
    let a := full q M Y Z φ D u k
    let g := linked q M Y Z φ D u k
    traceAt (a.field c i) x (a.entropy c i x) = traceAt (g.field c i) x (g.entropy c i x) := by
  let g := linked q M Y Z φ D u k
  have e : addition (M-q.Q) c i x = 0 := by
    unfold addition
    split <;> simp [offsetEnergy,hx]
  have b : (warm (M-q.Q) g).entropy c i x = g.entropy c i x := by
    rcases i with (_|j)|_
    · rfl
    · change Real.log ((g.field c (.inl (.inr j))).e x +
        addition (M-q.Q) c (.inl (.inr j)) x) = _
      rw [e,add_zero]
      rfl
    · rfl
  have f : ((warm (M-q.Q) g).field c i).e x = (g.field c i).e x := by
    exact (congrArg ((g.field c i).e x + ·) e).trans (add_zero _)
  change traceAt ((warm (M-q.Q) g).field c i) x ((warm (M-q.Q) g).entropy c i x) =
    traceAt (g.field c i) x (g.entropy c i x)
  rw [b,traceAt,traceAt,f]
  rfl

theorem face_eq (z : Vec) (i : Species) :
    (full q M Y Z φ D u k).face z i = (linked q M Y Z φ D u k).face z i := by
  have h : Slide.distance (M-q.Q) ((full q M Y Z φ D u k).geo.point z) = 0 :=
    (layers_initial q M Y Z φ D u).front z
  rw [Flow.face,Flow.face]
  dsimp only
  rw [trace q M Y Z φ D u k _ i _ h,trace q M Y Z φ D u k _ i _ h]
  rfl

theorem surfaces :
    let a := full q M Y Z φ D u k
    let g := linked q M Y Z φ D u k
    a.press = g.press ∧ a.shock = g.shock ∧ a.slip = g.slip := by
  refine ⟨?_,?_,?_⟩ <;> funext z <;> simp only [Flow.press,Flow.shock,Flow.slip,face_eq]

variable {q M Y Z φ D u k} {ψ : Scalar}

theorem solution (h : Solution (linked q M Y Z φ D u k)) :
    Solution (full q M Y Z φ D u k) := by
  refine ⟨h.geometry, h.cover, currents _ h.regular,fun c => ?_,?_⟩
  · exact (h.interior c).mono fun x hx => interior q M Y Z φ D u k c x hx
  · apply h.transmission.mono
    intro z hz i
    rw [face_eq]
    exact hz i

theorem finite (h : FiniteHeat (linked q M Y Z φ D u k) ψ) :
    FiniteHeat (full q M Y Z φ D u k) ψ := by
  obtain ⟨e,t,v⟩ := surfaces q M Y Z φ D u k
  refine ⟨h.compression,h.drag,h.visc,?_,?_,?_⟩
  · rw [e];exact h.press
  · rw [t];exact h.shock
  · rw [v];exact h.slip

theorem admissible (h : Admissible (linked q M Y Z φ D u k) ψ) :
    Admissible (full q M Y Z φ D u k) ψ :=
  ⟨solution h.localLaws,⟨h.traces.columns,h.traces.matrix⟩,h.test,finite h.finite⟩

end Preservation

section Heat

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

theorem physical_congr {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
    (a b : Flow C E I)
    (hg : a.geo = b.geo) (hs : a.shock = b.shock) (hl : a.slip = b.slip)
    (hd : a.drag = b.drag) (hv : a.visc = b.visc)
    (ψ : Scalar) (d : Readouts) (i : Fin 8) (hi : physical i) :
    a.eight ψ d i = b.eight ψ d i := by
  simp only [Flow.eight,hg,hs,hl,hd,hv]
  fin_cases i <;> simp +decide [physical] at hi ⊢

theorem physical_eq (ψ : Scalar) (d : Readouts) (i : Fin 8) (hi : physical i) :
    (full q M Y Z φ D u k).eight ψ d i = (linked q M Y Z φ D u k).eight ψ d i := by
  obtain ⟨-,t,v⟩ := surfaces q M Y Z φ D u k
  exact physical_congr (full q M Y Z φ D u k) (linked q M Y Z φ D u k) rfl t v rfl rfl ψ d i hi

end Heat

section Conduction

/-- The new temperature gradient is the old one scaled by a positive
factor. The axial heat received by only one component requires its own
conductivity multiplier in the Fourier law below. -/
theorem gradient (s : ℝ) (c i : Bool) (x : X) (j : Axis) :
    let f := Slide.field s c i
    dx j.succ f.e x = (1 + Slide.distance s x ^ 2) *
      dx j.succ (fun z => f.e z + offsetEnergy s c z) x := by
  dsimp only
  have hf := (Slide.energy_c1 s c i).differentiable le_rfl x
  have ho := (smooth s c).differentiable le_rfl x
  have h := (along (hf.add ho) j.succ).unique ((along hf j.succ).add (along ho j.succ))
  rw [h,Slide.energy_rate,offset_rate]
  have hj : basis j.succ 0 = 0 := by simp [basis, Pi.single_apply]
  rw [hj]
  have ht : 0 < 1 + Slide.distance s x ^ 2 := by positivity
  field_simp
  ring

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

def conductivity (c i : Bool) (x : X) : ℝ :=
  let d := Slide.distance (M-q.Q) x
  let H := lossRate k (initial q M Y Z φ D u) c x
  (if i then 1 + 2 * |d| * H else 1) * (1 + d^2)

theorem fourier (hk : ∀ x, 0 < k x) (c i : Bool) (x : X)
    (hx : x ∈ (full q M Y Z φ D u k).geo.cell c) :
    let f := (full q M Y Z φ D u k).field c (.inl (.inr i))
    let K := conductivity q M Y Z φ D u k c i x
    0 < K ∧ ∀ j : Axis, f.q x j = -K * dx j.succ f.e x := by
  let s := M-q.Q
  let p := initial q M Y Z φ D u
  let R := lossRate k p c x
  let d := Slide.distance s x
  have h : 0 < 1 + d^2 := by positivity
  cases i
  · change 0 < 1 * (1+d^2) ∧ _
    refine ⟨by positivity,fun j => ?_⟩
    change (Slide.field s c false).q x j + (if j = 0 then d *
        source k receiver p c (.inl (.inr false)) x else 0) =
        -(1*(1+d^2)) * dx j.succ (fun y => (Slide.field s c false).e y + offsetEnergy s c y) x
    have h₀ : source k receiver p c (.inl (.inr false)) x = 0 := by
      simp [source, deposit, receiver]
    rw [h₀,mul_zero,ite_self,add_zero,Slide.fourier,gradient]
    unfold d
    ring
  · have hh := receiver_flux q M Y Z φ D u hk c x hx
    change 0 < (1+2*|d| * R)*(1+d^2) ∧ _
    have hp : 0 < 1+2*|d| * R := hh.1
    refine ⟨mul_pos hp h, fun j => ?_⟩
    change ((linked q M Y Z φ D u k).field c receiver).q x j =
      -((1+2*|d| * R)*(1+d^2)) * dx j.succ
        (fun y => (Slide.field s c true).e y + offsetEnergy s c y) x
    rw [hh.2 j]
    change -(1+2*|d| * R) * dx j.succ (Slide.field s c true).e x = _
    rw [gradient]
    unfold d
    ring

theorem entropy_flux (hk : ∀ x, 0 < k x) (c i : Bool) (x : X) (ht : 0 ≤ x 0)
    (hx : x ∈ (full q M Y Z φ D u k).geo.cell c) :
    let f := (full q M Y Z φ D u k).field c (.inl (.inr i))
    ∀ j : Axis, 0 ≤ -(f.q x j) * dx j.succ f.e x / (f.e x)^2 := by
  dsimp only
  intro j
  obtain ⟨a,b⟩ := fourier q M Y Z φ D u k hk c i x hx
  have h := positive q M Y Z φ D u k c (.inl (.inr i)) x ht
  rw [b,neg_mul (conductivity _ _ _ _ _ _ _ _ _ _ _),neg_neg,mul_assoc,← pow_two]
  exact div_nonneg (mul_nonneg a.le (sq_nonneg _)) (sq_pos_of_pos h).le

end Conduction

section Entropy

/-- Specific entropy is log of the temperature. The heat carried by
conduction contributes q/T in addition to the entropy carried by mass. -/
def entropyCurrent (f : Bulk.Field) : Current :=
  fun k x => f.mass k x * (Real.log (f.e x)-1) + f.thermal k x / f.e x

theorem entropy_transport (f : Bulk.Field) (k : Slot) (x : X) (h : 0 < f.e x) :
    entropyCurrent f k x =
      f.mass k x * Real.log (f.e x) + Fin.cases 0 (f.q x) k / f.e x := by
  rw [entropyCurrent,Bulk.Field.thermal]
  field_simp
  ring

theorem entropy_rate {f : Bulk.Field} {x : X} (h : f.Regular x)
    (he : DifferentiableAt ℝ f.e x) (hp : 0 < f.e x) (k : Slot) :
    dx k (entropyCurrent f k) x = dx k (f.mass k) x * (Real.log (f.e x)-1) +
      dx k (f.thermal k) x / f.e x +
      -(Fin.cases (motive := fun _ => ℝ) 0 (f.q x) k) * dx k f.e x / (f.e x)^2 := by
  have hr : DifferentiableAt ℝ (entropyCurrent f k) x :=
    ((h.m k).mul ((he.log hp.ne').sub_const 1)).add (by
      simp only [div_eq_mul_inv]
      exact (h.u k).mul (he.inv hp.ne'))
  have hn : f.e (ray k x 0) ≠ 0 := by rw [ray_zero];exact hp.ne'
  have d := ((along (h.m k) k).mul (((along he k).log hn).sub_const 1)).add
    ((along (h.u k) k).div (along he k) hn)
  rw [(along hr k).unique d,ray_zero]
  change dx k (f.mass k) x * (Real.log (f.e x)-1) + f.mass k x * (dx k f.e x / f.e x) +
    (dx k (f.thermal k) x * f.e x - f.thermal k x * dx k f.e x) / (f.e x)^2 = _
  rw [show f.thermal k x = f.mass k x * f.e x + Fin.cases 0 (f.q x) k from rfl]
  field_simp
  ring

theorem entropy_identity {f : Bulk.Field} {x : X} (h : f.Regular x)
    (he : DifferentiableAt ℝ f.e x) (hp : 0 < f.e x) (hm : divergence f.mass x = 0) :
    divergence (entropyCurrent f) x = divergence f.thermal x / f.e x +
      ∑ j : Axis, -(f.q x j) * dx j.succ f.e x / (f.e x)^2 := by
  unfold divergence at *
  simp only [entropy_rate h he hp, sum_add_distrib, ← sum_mul, hm, zero_mul, zero_add, ← sum_div]
  congr 2
  rw [Fin.sum_univ_succ]
  simp

end Entropy

section Production

theorem thermal_increment {f : Bulk.Field} {u : Scalar} {x : X}
    (hf : f.Regular x) (hu : ContDiff ℝ 1 u) (hm : divergence f.mass x = 0) :
    divergence (Carrier.addE u f).thermal x =
      divergence f.thermal x + ∑ k, f.mass k x * dx k u x := by
  have d (k : Slot) : dx k ((Carrier.addE u f).thermal k) x = dx k (f.thermal k) x +
      dx k (f.mass k) x * u x + f.mass k x * dx k u x := by
    have a := (along (hf.u k) k).add
      ((along (hf.m k) k).mul (along (hu.differentiable le_rfl x) k))
    have b := along ((Carrier.regular_field hf hu).u k) k
    rw [Carrier.thermal_eq] at b ⊢
    simpa only [ray_zero, add_assoc] using b.unique a
  unfold divergence at *
  simp only [d, sum_add_distrib, ← sum_mul, hm,zero_mul,add_zero]

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

def supply (c i : Bool) (x : X) :=
  source k receiver (initial q M Y Z φ D u) c (.inl (.inr i)) x

theorem slide_regular (a : Flat k) (c i : Bool) (x : X) :
    ((linked q M Y Z φ D u k).field c (.inl (.inr i))).Regular x := by
  let p := initial q M Y Z φ D u
  let J : Species := .inl (.inr i)
  let F := load k p c J
  let H := source k receiver p c J
  let s := M-q.Q
  have h := Slide.regular s c i x
  have f := load_flat (layers_initial q M Y Z φ D u) a c J
  have t := source_flat receiver (layers_initial q M Y Z φ D u) a c J
  refine ⟨h.potential,h.velocity,h.deform,h.m,?_,?_⟩
  · exact fun j r => field_diff s x (field_axial F f j)
      (fun y => momentum_eq s F H (Slide.field s c i) y j) r (h.p j r)
  · exact fun r => field_diff s x t (thermal_eq s F H (Slide.field s c i)) r (h.u r)

theorem thermal (a : Flat k) (c i : Bool) (x : X) :
    divergence ((full q M Y Z φ D u k).field c (.inl (.inr i))).thermal x =
      1 + 2 * (Slide.drift x)^2 + supply q M Y Z φ D u k c i x := by
  let p := initial q M Y Z φ D u
  let J : Species := .inl (.inr i)
  let F := load k p c J
  let H := source k receiver p c J
  let s := M-q.Q
  have h := Slide.regular s c i x
  have t := source_flat receiver (layers_initial q M Y Z φ D u) a c J
  have hh := field_div s x t (thermal_eq s F H (Slide.field s c i)) h.u
  have hv : divergence (Slide.field s c i).thermal x = 1 + 2 * (Slide.drift x)^2 :=
    Slide.thermal s c i x
  rw [hv] at hh
  have g := thermal_increment (slide_regular q M Y Z φ D u k a c i x)
    (regular s c J) (Slide.continuity s c i x)
  rw [no_heat q M Y Z φ D u k,add_zero] at g
  exact g.trans hh

theorem supply_nonnegative (hk : ∀ x, 0 < k x) (c i : Bool) (x : X) :
    0 ≤ supply q M Y Z φ D u k c i x := by
  unfold supply source deposit
  split
  · exact power_nonneg (k x) (speed (initial q M Y Z φ D u) c x) (hk x).le
  · exact le_rfl

/-- Local entropy production includes unit shear loss, mutual drag,
received axial power, and the nonnegative conductive contribution. -/
theorem production (a : Flat k) (hk : ∀ x, 0 < k x) (c i : Bool) (x : X)
    (ht : 0 ≤ x 0) (hx : x ∈ (full q M Y Z φ D u k).geo.cell c) :
    let f := (full q M Y Z φ D u k).field c (.inl (.inr i))
    let H := 1 + 2 * (Slide.drift x)^2 + supply q M Y Z φ D u k c i x
    divergence (entropyCurrent f) x = H / f.e x +
      (∑ j : Axis, -(f.q x j) * dx j.succ f.e x / (f.e x)^2) ∧
    0 < H / f.e x ∧ H / f.e x ≤ divergence (entropyCurrent f) x := by
  let J : Species := .inl (.inr i)
  let s := M-q.Q
  have h := slide_regular q M Y Z φ D u k a c i x
  have he := ((Slide.energy_c1 s c i).add (smooth s c)).differentiable le_rfl x
  have hp := positive q M Y Z φ D u k c J x ht
  have eq := entropy_identity (Carrier.regular_field h (regular s c J)) he hp (Slide.continuity s c i x)
  erw [thermal q M Y Z φ D u k a c i x] at eq
  have hs := supply_nonnegative q M Y Z φ D u k hk c i x
  refine ⟨eq,div_pos (by positivity) hp,?_⟩
  exact (le_add_of_nonneg_right (sum_nonneg fun j _ =>
    entropy_flux q M Y Z φ D u k hk c i x ht hx j)).trans eq.ge

end Production

section Sheet

def traceFlux (a : Face.Trace) (n : Vec) (w : ℝ) : ℝ :=
  a.massFlux n w * (Real.log a.thermal - 1) + a.thermalFlux n w / a.thermal

def entropyJump (r : Face.Pair) : ℝ :=
  traceFlux r.plus r.normal r.speed - traceFlux r.minus r.normal r.speed

theorem normal_entropy (f : Bulk.Field) (x : X) (e : ℝ) (n : Vec) (w : ℝ) :
    normalFlux (entropyCurrent f) x n w = traceFlux (traceAt f x e) n w := by
  rw [traceFlux, ← normal_mass, ← normal_thermal]
  simp only [normalFlux, entropyCurrent, traceAt, mul_add, sum_add_distrib,
    sum_mul, sum_div, mul_assoc, mul_div_assoc]

theorem entropy_jump {C E I : Type*} [MeasurableSpace E] (g : Flow C E I)
    (z : E) (i : I) :
    g.geo.jump (g.current i entropyCurrent) z = entropyJump (g.face z i) := by
  simp only [Geometry.jump, Flow.current, entropyJump, Flow.face, ← normal_entropy]

/-- At a material interface with shared temperature, the entropy
source is exactly the work dissipated by friction divided by temperature. -/
theorem material_entropy {r : Face.Pair} {k c f : ℝ} {w : Vec} (h : r.Laws)
    (hm : r.mode = .material k c f w) (he : r.plus.thermal = r.minus.thermal) :
    entropyJump r = r.slip / r.minus.thermal := by
  have l := h.transmission
  rw [hm] at l
  have t : r.MaterialLaw k c f w := l
  have u := Face.Pair.heat h
  simp only [Face.Pair.compression,Face.Pair.shock,hm,zero_add] at u
  simp only [entropyJump,traceFlux,Face.Trace.massFlux,t.left,t.right,sub_self,mul_zero,
    zero_mul,zero_add,he,← sub_div]
  exact congrArg (· / r.minus.thermal) u

theorem sliding_entropy (s : ℝ) (i : Bool) (x : X) (hx : Slide.distance s x = 0)
    (ht : 0 ≤ x 0) :
    let T := 2 + x 0 - (Slide.drift x)^2 / 2
    entropyJump (Slide.pair s i x) = 1 / T ∧ 0 < T := by
  have eq (c : Bool) : (Slide.state s c i x).thermal = 2 + x 0 - (Slide.drift x)^2 / 2 := by
    simp only [Slide.state,traceAt,Slide.field,hx,mul_zero,sub_zero]
  have r := material_entropy (Slide.transmission s i x)
    (show (Slide.pair s i x).mode = .material 1 (-1) 0 (Slide.wall s) from rfl)
    ((eq true).trans (eq false).symm)
  rw [Slide.friction] at r
  refine ⟨r.trans (congrArg (1 / ·) (eq false)),?_⟩
  have l := sliding_lower s false i x ht
  simp only [offsetEnergy,Slide.field,hx,Real.arctan_zero,sub_self,mul_zero,add_zero,sub_zero] at l
  linarith only [ht,l]

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

/-- The entropy produced per sliding component on the moving sheet is
the reciprocal of the common temperature, since the friction loss is one. -/
theorem surface_production (z : Vec) (i : Bool)
    (ht : 0 ≤ (full q M Y Z φ D u k).geo.point z 0) :
    let g := full q M Y Z φ D u k
    let x := g.geo.point z
    let T := 2 + x 0 - (Slide.drift x)^2 / 2
    let J := g.geo.jump (g.current (.inl (.inr i)) entropyCurrent) z
    J = 1 / T ∧ 0 < J := by
  let s := M-q.Q
  let x := (full q M Y Z φ D u k).geo.point z
  have d : Slide.distance s x = 0 := (layers_initial q M Y Z φ D u).front z
  obtain ⟨a,b⟩ := sliding_entropy s i x d ht
  have r : (full q M Y Z φ D u k).face z (.inl (.inr i)) = Slide.pair s i x := by
    rw [face_eq,linked,Axial.face receiver (layers_initial q M Y Z φ D u)]
    exact Slide.face_eq s z i
  dsimp only
  rw [entropy_jump,r,a]
  exact ⟨rfl,one_div_pos.mpr b⟩

end Sheet

end Kasumi.PositiveSlide
#print axioms Kasumi.PositiveSlide.unchanged
#print axioms Kasumi.PositiveSlide.smooth
#print axioms Kasumi.PositiveSlide.regular
#print axioms Kasumi.PositiveSlide.currents
#print axioms Kasumi.PositiveSlide.offset_rate
#print axioms Kasumi.PositiveSlide.material_derivative
#print axioms Kasumi.PositiveSlide.no_heat
#print axioms Kasumi.PositiveSlide.sliding_lower
#print axioms Kasumi.PositiveSlide.positive
#print axioms Kasumi.PositiveSlide.interior
#print axioms Kasumi.PositiveSlide.trace
#print axioms Kasumi.PositiveSlide.face_eq
#print axioms Kasumi.PositiveSlide.surfaces
#print axioms Kasumi.PositiveSlide.solution
#print axioms Kasumi.PositiveSlide.finite
#print axioms Kasumi.PositiveSlide.admissible
#print axioms Kasumi.PositiveSlide.physical_congr
#print axioms Kasumi.PositiveSlide.physical_eq
#print axioms Kasumi.PositiveSlide.gradient
#print axioms Kasumi.PositiveSlide.fourier
#print axioms Kasumi.PositiveSlide.entropy_flux
#print axioms Kasumi.PositiveSlide.entropy_transport
#print axioms Kasumi.PositiveSlide.entropy_rate
#print axioms Kasumi.PositiveSlide.entropy_identity
#print axioms Kasumi.PositiveSlide.thermal_increment
#print axioms Kasumi.PositiveSlide.slide_regular
#print axioms Kasumi.PositiveSlide.thermal
#print axioms Kasumi.PositiveSlide.supply_nonnegative
#print axioms Kasumi.PositiveSlide.production
#print axioms Kasumi.PositiveSlide.normal_entropy
#print axioms Kasumi.PositiveSlide.entropy_jump
#print axioms Kasumi.PositiveSlide.material_entropy
#print axioms Kasumi.PositiveSlide.sliding_entropy
#print axioms Kasumi.PositiveSlide.surface_production
