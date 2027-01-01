import traction_evolution

/-! Initial velocities allowing a smooth start have empty interior in
the C¹ norm on the material, whenever a regular one-sided patch exists.
The perturbations leave the velocity unchanged on the whole level set. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {b : Body} {H : Vec → ℝ} {p : Vec} {u : Vec → Vec}

def normal (H : Vec → ℝ) (p : Vec) : Vec :=
  fun j => fderiv ℝ H p (Pi.single j 1)

def vary (u : Vec → Vec) (H : Vec → ℝ) (w : Vec) (a : ℝ) (x : Vec) :=
  u x + a • (H x • w)

def stressPair (A : Mat) (w n : Vec) :=
  contract (fun i j => 2 * deviator (fun a b => A a b + A b a) i j)
    (fun i j => w i * n j)

theorem pair_shift (A : Mat) (w n : Vec) (a : ℝ) :
    stressPair (fun i j => A i j + a * (w i * n j)) w n =
      stressPair A w n + 2*a*(pair w w * pair n n + (pair w n)^2/3) := by
  simp [stressPair,contract,deviator,trace,eye,pair,Fin.sum_univ_three]
  ring

theorem nonzero_normal (hn : fderiv ℝ H p ≠ 0) : normal H p ≠ 0 := by
  intro he
  apply hn
  ext x
  rw [← trace_outer H (fun _ => x) p]
  have hz (i : Axis) : fderiv ℝ H p (Pi.single i 1) = 0 := congrFun he i
  simp [trace,outer,hz]

theorem tangent_exists (hn : fderiv ℝ H p ≠ 0) :
    ∃ w : Vec, w ≠ 0 ∧ fderiv ℝ H p w = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, normal H p i ≠ 0 := by
    by_contra! he
    exact nonzero_normal hn (funext he)
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨normal H p i • (Pi.single j 1 : Vec) - normal H p j • (Pi.single i 1 : Vec),?_,?_⟩
  · intro he
    apply hi
    simpa [Pi.single_apply,hj,Ne.symm hj] using congrFun he j
  · simp [normal,map_sub,map_smul,mul_comm]

theorem pair_positive {v : Vec} (hv : v ≠ 0) : 0 < pair v v := by
  have hs := Motion.sq_pos v
  have hn := mt (Motion.sq_eq_zero v).mp hv
  have h := lt_of_le_of_ne hs (Ne.symm hn)
  unfold sq at h
  linarith

theorem vary_smooth (hu : ContDiff ℝ 1 u) (hH : ContDiff ℝ 1 H) (w : Vec) (a : ℝ) :
    ContDiff ℝ 1 (vary u H w a) :=
  hu.add ((hH.smul contDiff_const).const_smul a)

theorem vary_rate (hu : ContDiff ℝ 1 u) (hH : ContDiff ℝ 1 H) (w p : Vec) (a : ℝ) :
    contract (firstStress (vary u H w a) p) (outer H (fun _ => w) p) =
      stressPair (spatial u p) w (normal H p) +
      2*a*(pair w w * pair (normal H p) (normal H p) + (pair w (normal H p))^2/3) := by
  have hs : spatial (vary u H w a) p =
      fun i j => spatial u p i j + a * (w i * normal H p j) := by
    funext i j
    have he := (hu.differentiable le_rfl p).hasFDerivAt.add
      (((hH.differentiable le_rfl p).hasFDerivAt.smul_const w).const_smul a)
    unfold spatial vary
    rw [he.fderiv]
    simp [normal,mul_comm]
  change stressPair (spatial (vary u H w a) p) w (normal H p) = _
  rw [hs,pair_shift]

theorem vary_close (b : Body) (hu : ContDiff ℝ 1 u) (hH : ContDiff ℝ 1 H)
    (w : Vec) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ b.region,
      ‖vary u H w a x - u x‖ + ‖fderiv ℝ (vary u H w a) x - fderiv ℝ u x‖ < η := by
  let g := fun x => H x • w
  have hg : ContDiff ℝ 1 g := hH.smul contDiff_const
  have he (a : ℝ) (x : Vec) : fderiv ℝ (vary u H w a) x - fderiv ℝ u x =
      a • fderiv ℝ g x := by
    have hh := ((hu.differentiable le_rfl x).hasFDerivAt.add
      ((hg.differentiable le_rfl x).hasFDerivAt.const_smul a)).fderiv
    change fderiv ℝ (fun y => u y + a • g y) x - _ = _
    rw [hh,add_sub_cancel_left]
  have hc : Continuous (fun z : ℝ × Vec =>
      ‖z.1 • g z.2‖ + ‖z.1 • fderiv ℝ g z.2‖) :=
    (continuous_fst.smul (hg.continuous.comp continuous_snd)).norm.add
      (continuous_fst.smul ((hg.continuous_fderiv le_rfl).comp continuous_snd)).norm
  have hh := tube (b := b) (P := fun z => ‖z.1 • g z.2‖ +
      ‖z.1 • fderiv ℝ g z.2‖ < η) fun x _ =>
    hc.continuousAt.eventually_lt (continuousAt_const (y := η)) (by simpa using hη)
  filter_upwards [hh] with a ha
  intro x hx
  rw [he]
  simpa only [vary,add_sub_cancel_left,g] using ha x hx

theorem keep_readings (A : Set Vec) (ha : A.Finite) (hg : H p = 0) (hH : ContDiff ℝ 2 H) :
    ∃ G : Vec → ℝ, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 p] H ∧
      ∀ x ∈ A ∪ {x | H x = 0}, G x = 0 := by
  have hm : p ∈ (A \ {p})ᶜ := by simp
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((ha.diff (t := {p})).isClosed.isOpen_compl.mem_nhds hm)
  let φ : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
  refine ⟨fun x => φ x * H x,(φ.contDiff (n := 2)).mul hH,?_,?_⟩
  · filter_upwards [φ.eventuallyEq_one] with x hx
    rw [show φ x = 1 from hx,one_mul]
  · intro x hx
    change φ x * H x = 0
    rcases hx with hx|hx
    · by_cases he : x = p
      · rw [he,hg,mul_zero]
      have hl : r ≤ dist x p := le_of_not_gt fun h =>
        hs (show x ∈ ball p r from h) ⟨hx,he⟩
      rw [φ.zero_of_le_dist (show φ.rOut ≤ dist x p from hl),zero_mul]
    · rw [show H x = 0 from hx,mul_zero]

theorem unstable_start (hp : p ∈ b.region) (hg : Patch b H p) (hH : ContDiff ℝ 2 H)
    (hn : fderiv ℝ H p ≠ 0) (hu : ContDiff ℝ 1 u) {η : ℝ} (hη : 0 < η)
    (A : Set Vec) (ha : A.Finite) :
    ∃ v : Vec → Vec, ContDiff ℝ 1 v ∧ (ContDiff ℝ 2 u → ContDiff ℝ 2 v) ∧
      EqOn v u (A ∪ {x | H x = 0}) ∧
      (∀ x ∈ b.region, ‖v x - u x‖ + ‖fderiv ℝ v x - fderiv ℝ u x‖ < η) ∧
      ∀ (m : Motion) (c T ε : ℝ), 0 < T → m.Balance b c T ε →
        EqOn (m.pos 0) id b.region → EqOn (m.vel 0) v b.region → ¬ SmoothStart m b := by
  obtain ⟨w,hw,ht⟩ := tangent_exists hn
  have hw' := pair_positive hw
  have hn' := pair_positive (nonzero_normal hn)
  let L := pair w w * pair (normal H p) (normal H p) + (pair w (normal H p))^2/3
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨G,hG,hnear,hzero⟩ := keep_readings A ha hg.level hH
  have hH' : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (vary_close b hu hH' w hη)
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, dist a 0 < r ∧
      stressPair (spatial u p) w (normal H p) + 2*a*L ≠ 0 := by
    by_cases hh : stressPair (spatial u p) w (normal H p) + 2*(r/2)*L = 0
    · refine ⟨r/4,by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith,?_⟩
      intro he
      have heq := add_left_cancel (hh.trans he.symm)
      have heq' := mul_right_cancel₀ hL.ne' heq
      linarith only [heq',hr]
    · exact ⟨r/2,by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith,hh⟩
  refine ⟨vary u G w a,vary_smooth hu hH' w a,?_,?_,hr' ha,?_⟩
  · exact fun hu' => hu'.add ((hG.smul contDiff_const).const_smul a)
  · intro x hx
    simp [vary,hzero x hx]
  · intro m c T ε hT h hi hv hc
    have he := balance_condition h hT hc hi (vary_smooth hu hH' w a) hv hp hg hH w ht
    have hnG : normal G p = normal H p := by
      funext i
      simp only [normal,hnear.fderiv_eq]
    have heG : outer H (fun _ => w) p = outer G (fun _ => w) p := by
      funext i j
      simp only [outer,hnear.fderiv_eq]
    rw [heG,vary_rate hu hH',hnG] at he
    exact ha' he

/-- For every finite set of exact velocity sensors there are smooth
initial fields indistinguishable even with all interface values supplied.
The first has an evolution on the requested interval. The other has
no smooth start on any positive interval. -/
theorem finite_samples (hp : p ∈ b.region) (hg : Patch b H p) (hH : ContDiff ℝ 2 H)
    (hn : fderiv ℝ H p ≠ 0) (A : Set Vec) (ha : A.Finite)
    (d : Drift) (hd : ContDiff ℝ 2 d.U) (hq : d.quiet b)
    {η c T : ℝ} (hη : 0 < η) (hT : 0 < T) (hc : 0 < dilation c T) :
    let f := d.launch c
    (∃ m : Motion, Evolution m b c T f ∧ SmoothStart m b) ∧
    ∃ v : Vec → Vec, ContDiff ℝ 2 v ∧ EqOn v f (A ∪ {x | H x = 0}) ∧
      (∀ x ∈ b.region, ‖v x - f x‖ + ‖fderiv ℝ v x - fderiv ℝ f x‖ < η) ∧
      (¬ ∃ m : Motion, Evolution m b c T v ∧ SmoothStart m b) ∧
      ∀ (n : Motion) (c' L ε : ℝ), 0 < L → n.Balance b c' L ε →
        EqOn (n.pos 0) id b.region → EqOn (n.vel 0) v b.region → ¬ SmoothStart n b := by
  have hf : ContDiff ℝ 2 (d.launch c) := (contDiff_id.const_smul c).add hd
  obtain ⟨v,_,hv,he,hl,hno⟩ := unstable_start hp hg hH hn (hf.of_le (by norm_num)) hη A ha
  refine ⟨⟨_,quiet_flight hq hc,smooth_flight hd c b⟩,v,hv hf,he,hl,?_,hno⟩
  rintro ⟨m,hm,hs⟩
  exact hno m c T 0 hT hm.toBalance hm.start hm.speed hs

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.pair_shift
#print axioms Kasumi.FreeBoundary.Traction.nonzero_normal
#print axioms Kasumi.FreeBoundary.Traction.tangent_exists
#print axioms Kasumi.FreeBoundary.Traction.pair_positive
#print axioms Kasumi.FreeBoundary.Traction.vary_smooth
#print axioms Kasumi.FreeBoundary.Traction.vary_rate
#print axioms Kasumi.FreeBoundary.Traction.vary_close
#print axioms Kasumi.FreeBoundary.Traction.keep_readings
#print axioms Kasumi.FreeBoundary.Traction.unstable_start
#print axioms Kasumi.FreeBoundary.Traction.finite_samples
