import medium_balance

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def account (z : Book) (err : ℝ) : Sweep.Ledger :=
  ⟨z.2.1,z.1 0,z.1 1,z.1 2,z.1 3,z.2.2.1,z.2.2.2,err⟩

def energy (S : System H) (y : State H) :=
  bilinear S.inertia y.2.1 y.2.1 / 2 + stored S.L S.b y.1

def invariant (S : System H) (y : State H) :=
  energy S y + heat y.2.2 + y.2.2.2.2.1 - y.2.2.2.2.2

variable {S : System H} {q v : H} {T t : ℝ} {x : ℝ → State H}

theorem grows {f d : ℝ → ℝ} (h : ∀ s ∈ Icc 0 T, HasDerivAt f (d s) s ∧ 0 ≤ d s) :
    MonotoneOn f (Icc 0 T) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun s hs => (h s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
    (fun s hs => (h s (interior_subset hs)).2.trans (h s (interior_subset hs)).1.deriv.ge)

variable {M : H → H → ℝ}

theorem book_losses (hi : x 0 = start q v)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun r => (x r).2.2) (changes S (x s).2.1 (x s).2.2) s) (ht : t ∈ Icc 0 T) :
    (∀ i, 0 ≤ (x t).2.2.1 i) ∧ 0 ≤ (x t).2.2.2.1 ∧ 0 ≤ (x t).2.2.2.2.1 := by
  have base := left_mem_Icc.mpr (ht.1.trans ht.2)
  refine ⟨fun i => ?_,?_,?_⟩
  · have h := grows (f:=fun s => (x s).2.2.1 i) (T:=T)
      (d:=fun s => factor S (x s).2.2 * (S.ports i).loss (x s).2.1)
      (fun s hs => ⟨hasDerivAt_pi.mp (first_rate (hd s hs)) i,
        mul_nonneg (factor_positive S _).le (Port.loss_nonneg _ _)⟩) base ht ht.1
    simpa [hi,start] using h
  · have h := grows (f:=fun s => (x s).2.2.2.1) (T:=T)
      (d:=fun s => S.inlet.shock (x s).2.1)
      (fun s hs => ⟨first_rate (second_rate (hd s hs)),Port.shock_nonneg _ _⟩) base ht ht.1
    simpa [hi,start] using h
  · have h := grows (f:=fun s => (x s).2.2.2.2.1) (T:=T)
      (d:=fun s => S.inlet.rev (x s).2.1)
      (fun s hs => ⟨first_rate (second_rate (second_rate (hd s hs))),Port.rev_nonneg _ _⟩)
      base ht ht.1
    simpa [hi,start] using h

theorem book_work_ceiling (hi : x 0 = start q v)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun r => (x r).2.2) (changes S (x s).2.1 (x s).2.2) s) (ht : t ∈ Icc 0 T) :
    (x t).2.2.2.2.2 ≤ t * S.inlet.cap := by
  have h := cap_path (E:=fun s => (x s).2.2.2.2.2) (C:=S.inlet.cap) ht.1
    (fun s hs => ⟨_, second_rate (second_rate (second_rate
      (hd s ⟨hs.1,hs.2.trans ht.2⟩))), S.inlet.input_le _⟩)
  simpa [hi,start] using h

theorem losses (hx : TestMotion S M q v T x) (ht : t ∈ Icc 0 T) :
    (∀ i, 0 ≤ (x t).2.2.1 i) ∧ 0 ≤ (x t).2.2.2.1 ∧ 0 ≤ (x t).2.2.2.2.1 :=
  book_losses (S:=S) hx.1 (fun s hs => (hx.2 s hs).2.2.2) ht

theorem work_ceiling (hx : TestMotion S M q v T x) (ht : t ∈ Icc 0 T) :
    (x t).2.2.2.2.2 ≤ t * S.inlet.cap :=
  book_work_ceiling (S:=S) hx.1 (fun s hs => (hx.2 s hs).2.2.2) ht

variable [CompleteSpace H]

def testEnergy (S : System H) (M : H → H → ℝ) (y : State H) :=
  M y.2.1 y.2.1 / 2 + stored S.L S.b y.1

def testInvariant (S : System H) (M : H → H → ℝ) (y : State H) :=
  testEnergy S M y + heat y.2.2 + y.2.2.2.2.1 - y.2.2.2.2.2

def KineticRate (M : H → H → ℝ) : Prop :=
  ∀ {u : ℝ → H} {a : H} {s : ℝ}, HasDerivAt u a s →
    HasDerivAt (fun r => M (u r) (u r) / 2) (M a (u s)) s

theorem test_stationary (rate : KineticRate M) (hx : TestMotion S M q v T x)
    (ht : t ∈ interior (Icc 0 T)) :
    HasDerivAt (fun s => testInvariant S M (x s)) 0 t := by
  obtain ⟨hg,_,⟨a,hv,ha⟩,hz⟩ := hx.2 t (interior_subset ht)
  have hp := stored_rate S.L S.b (q:=fun s => (x s).1) (v:=fun s => (x s).2.1) (t:=t) (by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    obtain ⟨h,hq,⟨_,hd,_⟩,_⟩ := hx.2 s hs
    exact ⟨h,hq,hd.continuousAt⟩)
  have hc := second_rate (second_rate hz)
  refine (((((rate hv).add hp).add (heat_rate hz)).add (first_rate hc)).sub
    (second_rate hc)).congr_deriv ?_
  change M a (x t).2.1 + ⟪stress S.L S.b (x t).1,(x t).2.1⟫ +
    heat (changes S (x t).2.1 (x t).2.2) + S.inlet.rev (x t).2.1 - S.inlet.input (x t).2.1 = 0
  rw [stress_work _ _ hg,ha,applied_power,sub_self]

theorem test_conserved (rate : KineticRate M) (hx : TestMotion S M q v T x) (ht : t ∈ Icc 0 T) :
    testInvariant S M (x t) = testEnergy S M (start q v) := by
  let f := fun s => testInvariant S M (x s)
  have hc : ContinuousOn f (Icc 0 T) := by
    intro s hs
    obtain ⟨hg,hq,⟨_,hv,_⟩,hz⟩ := hx.2 s hs
    have hk := (rate hv).continuousAt
    have hp : ContinuousAt (fun t => stored S.L S.b (x t).1) s := (stored_lip S.L S.b hg).at_continuous.comp (f:=fun t => (x t).1) hq.continuousAt
    have hw := second_rate (second_rate hz)
    exact ((((hk.add hp).add (heat_rate hz).continuousAt).add (first_rate hw).continuousAt).sub
      (second_rate hw).continuousAt).continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc 0 T)) :=
    fun s hs => (test_stationary rate hx hs).differentiableAt.differentiableWithinAt
  have hi := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he : f t = f 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hd
      (fun _ h => (test_stationary rate hx h).deriv.le) hi ht ht.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hd
      (fun _ h => (test_stationary rate hx h).deriv.ge) hi ht ht.1)
  refine he.trans ?_
  simp [f,testInvariant,hx.1,start,heat]

theorem test_ledger (rate : KineticRate M) (hx : TestMotion S M q v T x) (ht : t ∈ Icc 0 T) :
    Sweep.Balanced (testEnergy S M (start q v)) (testEnergy S M (x t)) (account (x t).2.2 0) ∧
      Sweep.Nonnegative (account (x t).2.2 0) := by
  obtain ⟨hf,hs,hr⟩ := losses hx ht
  refine ⟨?_,hs,hf 0,hf 1,hf 2,hf 3,hr⟩
  have he := test_conserved rate hx ht
  simp only [testInvariant,heat,Fin.sum_univ_four] at he
  simp only [Sweep.Balanced,account]
  linarith only [he]

theorem stationary (hx : Weak S q v T x) (ht : t ∈ interior (Icc 0 T)) :
    HasDerivAt (fun s => invariant S (x s)) 0 t :=
  test_stationary (fun h => metric_rate S.inertia h) hx ht

theorem conserved (hx : Weak S q v T x) (ht : t ∈ Icc 0 T) :
    invariant S (x t) = energy S (start q v) :=
  test_conserved (fun h => metric_rate S.inertia h) hx ht

theorem ledger (hx : Weak S q v T x) (ht : t ∈ Icc 0 T) :
    Sweep.Balanced (energy S (start q v)) (energy S (x t)) (account (x t).2.2 0) ∧
      Sweep.Nonnegative (account (x t).2.2 0) :=
  test_ledger (fun h => metric_rate S.inertia h) hx ht

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.grows
#print axioms Kasumi.FreeBoundary.Medium.losses
#print axioms Kasumi.FreeBoundary.Medium.work_ceiling
#print axioms Kasumi.FreeBoundary.Medium.stationary
#print axioms Kasumi.FreeBoundary.Medium.conserved
#print axioms Kasumi.FreeBoundary.Medium.ledger
#print axioms Kasumi.FreeBoundary.Medium.test_stationary
#print axioms Kasumi.FreeBoundary.Medium.test_conserved
#print axioms Kasumi.FreeBoundary.Medium.test_ledger
#print axioms Kasumi.FreeBoundary.Medium.book_losses
#print axioms Kasumi.FreeBoundary.Medium.book_work_ceiling
