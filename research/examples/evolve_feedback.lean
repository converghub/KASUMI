import EvolveMotion3D
import EvolveSolid
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Self-consistent motion of arbitrary material sets. Displacements and
internal fields determine an Eulerian velocity and a material rate. -/
noncomputable section
namespace Kasumi.Evolve.Feedback
open EvolveMotion Set Metric
open scoped NNReal BoundedContinuousFunction

section Geometry
open Set Metric MeasureTheory
open scoped symmDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H G : E ≃ₜ E} {S : Set E} {x : E} {R : ℝ}

/-- A witness works also for an empty frontier, without a distance-to-empty convention. -/
def band (A : Set E) (R : ℝ) := {x | ∃ y ∈ frontier A, dist x y ≤ R}

theorem ball_crossing {A : Set E} (hi : (closedBall x R ∩ A).Nonempty)
    (ho : (closedBall x R ∩ Aᶜ).Nonempty) : x ∈ band A R := by
  have cover : closedBall x R ⊆ closure A ∪ closure Aᶜ := by
    intro p _
    by_cases hp : p ∈ A
    · exact Or.inl (subset_closure hp)
    · exact Or.inr (subset_closure hp)
  obtain ⟨y,hy,hm⟩ := isPreconnected_closed_iff.mp (convex_closedBall x R).isPreconnected
    _ _ isClosed_closure isClosed_closure cover
    (hi.mono (inter_subset_inter_right _ subset_closure))
    (ho.mono (inter_subset_inter_right _ subset_closure))
  exact ⟨y,by rwa [frontier_eq_closure_inter_closure], (dist_comm x y).le.trans hy⟩

theorem disagreement (h : ∀ p, dist (H p) (G p) ≤ R) :
    (H '' S) ∆ (G '' S) ⊆ band (G '' S) R := by
  intro x hx
  obtain ⟨p,rfl⟩ := H.surjective x
  have hp : G p ∈ closedBall (H p) R := (dist_comm _ _).le.trans (h p)
  have hc : H p ∈ closedBall (H p) R := mem_closedBall_self (dist_nonneg.trans (h p))
  have he : H p ∈ H '' S ↔ G p ∈ G '' S := by
    rw [H.injective.mem_set_image, G.injective.mem_set_image]
  rcases mem_symmDiff.mp hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ball_crossing ⟨G p,hp,he.mp h₁⟩ ⟨H p,hc,h₂⟩
  · exact ball_crossing ⟨H p,hc,h₁⟩ ⟨G p,hp,mt he.mpr h₂⟩

theorem outside_band (h : ∀ p, dist (H p) (G p) ≤ R) (hx : x ∉ band (G '' S) R) :
    x ∈ H '' S ↔ x ∈ G '' S := by
  constructor
  · exact fun hh => by_contra fun hg => hx (disagreement h (mem_symmDiff.mpr (.inl ⟨hh,hg⟩)))
  · exact fun hg => by_contra fun hh => hx (disagreement h (mem_symmDiff.mpr (.inr ⟨hg,hh⟩)))

theorem phase_measure [MeasurableSpace E] (μ : Measure E)
    (h : ∀ p, dist (H p) (G p) ≤ R) (S : Set E) :
    μ ((H '' S) ∆ (G '' S)) ≤ μ (band (G '' S) R) :=
  measure_mono (disagreement h)

omit [NormedSpace ℝ E] in
theorem frontier_distance (h : ∀ p, dist (H p) (G p) ≤ R) (S : Set E) :
    hausdorffDist (frontier (H '' S)) (frontier (G '' S)) ≤ R := by
  rw [← H.image_frontier, ← G.image_frontier]
  apply hausdorffDist_le_of_mem_dist (dist_nonneg.trans (h 0))
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨G p,mem_image_of_mem G hp,h p⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨H p,mem_image_of_mem H hp,(dist_comm _ _).le.trans (h p)⟩

open Coupled (Vec)

def halfSpace : Set Vec := {x | x 0 ≤ 0}
def translate (ε : ℝ) : Vec ≃ₜ Vec := Homeomorph.addRight (Pi.single 0 ε : Vec)

theorem translation_dist {ε : ℝ} (he : 0 < ε) (p : Vec) :
    dist p (translate ε p) = ε := by
  change dist p (p + (Pi.single 0 ε : Vec)) = ε
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,Pi.norm_single,Real.norm_eq_abs,abs_of_pos he]

theorem translated_half {ε : ℝ} {x : Vec} : x ∈ translate ε '' halfSpace ↔ x 0 ≤ ε := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    change p 0 ≤ 0 at hp
    change p 0 + (Pi.single 0 ε : Vec) 0 ≤ ε
    simpa using hp
  · intro hx
    refine ⟨x - (Pi.single 0 ε : Vec),?_,sub_add_cancel _ _⟩
    change x 0 - (Pi.single 0 ε : Vec) 0 ≤ 0
    simpa using hx

def phaseError (ε : ℝ) (x : Vec) :=
  |halfSpace.indicator (fun _ => (1 : ℝ)) x -
   (translate ε '' halfSpace).indicator (fun _ => (1 : ℝ)) x|

theorem jump_strip {ε : ℝ} {x : Vec} (h : x 0 ∈ Ioo 0 ε) : phaseError ε x = 1 := by
  have ha : x ∉ halfSpace := not_le.mpr h.1
  have hb : x ∈ translate ε '' halfSpace := translated_half.mpr h.2.le
  simp [phaseError,ha,hb]

theorem jump_positive {ε : ℝ} (he : 0 < ε) :
    0 < volume {x : Vec | phaseError ε x = 1} := by
  let p : Vec := Pi.single 0 (ε / 2)
  have hp : p 0 ∈ Ioo 0 ε := by simpa [p] using And.intro (half_pos he) (half_lt_self he)
  apply Measure.measure_pos_of_mem_nhds volume (x := p)
  exact Filter.mem_of_superset ((isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds hp)
    fun _ hx => jump_strip hx

theorem sharp_jump {ε : ℝ} (he : 0 < ε) : IsGreatest (range (phaseError ε)) 1 := by
  constructor
  · let x : Vec := Pi.single 0 ε
    have ha : x ∉ halfSpace := by simpa [x,halfSpace] using he
    have hb : x ∈ translate ε '' halfSpace := translated_half.mpr (by simp [x])
    exact ⟨x,by simp [phaseError,ha,hb]⟩
  · rintro _ ⟨x,rfl⟩
    by_cases ha : x ∈ halfSpace <;> by_cases hb : x ∈ translate ε '' halfSpace <;>
      simp [phaseError,ha,hb]

end Geometry

abbrev Configuration (E F : Type*) [NormedAddCommGroup E] := (E →ᵇ E) × F

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {a b t δ ε : ℝ} {K L : ℝ≥0}
  {law : ℝ → Configuration E F → Configuration E F}
  {z y d : ℝ → Configuration E F} {q : F}

def place (u : Configuration E F) : C(E,E) :=
  ⟨fun p => p + u.1 p, continuous_id.add u.1.continuous⟩

/-- First output is a velocity on physical space, second a rate
on the material variables. Only the velocity is pulled back. -/
def evolution (law : ℝ → Configuration E F → Configuration E F)
    (s : ℝ) (u : Configuration E F) : Configuration E F :=
  ((law s u).1.compContinuous (place u), (law s u).2)

structure Regular (law : ℝ → Configuration E F → Configuration E F)
    (K L : ℝ≥0) (a b : ℝ) : Prop where
  space : ∀ s ∈ Icc a b, ∀ u, LipschitzWith K ((law s u).1)
  states : Spatial law L a b
  time : Temporal law a b

theorem positions (u w : Configuration E F) (p : E) :
    dist (place u p) (place w p) ≤ dist u w := by
  change dist (p + u.1 p) (p + w.1 p) ≤ _
  rw [dist_add_left, Prod.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist p).trans (le_max_left _ _)

theorem generator_lip (h : Regular law K L a b) :
    Spatial (evolution law) (K+L) a b := by
  intro s hs
  apply LipschitzWith.of_dist_le_mul
  intro u w
  have hb := (h.states s hs).dist_le_mul u w
  rw [Prod.dist_eq] at hb
  rw [Prod.dist_eq, NNReal.coe_add, add_mul]
  refine max_le ((BoundedContinuousFunction.dist_le (by positivity)).mpr ?_)
    ((le_max_right _ _).trans (hb.trans (le_add_of_nonneg_left (by positivity))))
  intro p
  refine (dist_triangle _ ((law s u).1 (place w p)) _).trans (add_le_add ?_ ?_)
  · exact ((h.space s hs u).dist_le_mul (place u p) (place w p)).trans
      (mul_le_mul_of_nonneg_left (positions u w p) K.coe_nonneg)
  · exact (BoundedContinuousFunction.dist_coe_le_dist (place w p)).trans
      ((le_max_left _ _).trans hb)

theorem generator_time (h : Regular law K L a b) : Temporal (evolution law) a b := by
  intro u
  exact (((BoundedContinuousFunction.lipschitz_compContinuous (place u)).continuous.comp_continuousOn (h.time u).fst)).prodMk (h.time u).snd

def speed (law : ℝ → Configuration E F → Configuration E F)
    (z : ℝ → Configuration E F) (s : ℝ) (x : E) := (law s (z s)).1 x

def trajectory (z : ℝ → Configuration E F) (p : E) (s : ℝ) := place (z s) p

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

structure Solves (law : ℝ → Configuration E F → Configuration E F)
    (a b : ℝ) (q : F) (z : ℝ → Configuration E F) : Prop where
  init : z a = (0, q)
  ode : Track (evolution law) a b z

theorem transported (hz : Solves law a b q z) :
    Motion (speed law z) a b (trajectory z) := by
  refine ⟨fun p => by simp [trajectory,place,hz.init], ?_⟩
  intro p s hs
  let A : Configuration E F →L[ℝ] E :=
    (BoundedContinuousFunction.evalCLM ℝ p).comp (ContinuousLinearMap.fst ℝ _ _)
  exact (A.hasFDerivAt.comp_hasDerivWithinAt s (hz.ode s hs)).const_add p

theorem actual_time (h : Regular law K L a b) (hz : Solves law a b q z) :
    Temporal (speed law z) a b := by
  have hj : ContinuousOn (fun u : Configuration E F × ℝ => law u.2 u.1)
      (univ ×ˢ Icc a b) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ L (fun p _ => h.time p)
      (fun s hs => (h.states s hs).lipschitzOnWith)
  have hc : ContinuousOn (fun s => law s (z s)) (Icc a b) :=
    hj.comp ((exact_track hz.ode).cont.prodMk continuousOn_id) (fun _ hs => ⟨trivial,hs⟩)
  intro p
  exact (BoundedContinuousFunction.evalCLM ℝ p).continuous.comp_continuousOn hc.fst

theorem self_consistent [CompleteSpace E] [CompleteSpace F]
    (h : Regular law K L a b) (hab : a ≤ b) (q : F) :
    ∃ z, Solves law a b q z ∧
      (∀ y, Solves law a b q y → EqOn z y (Icc a b)) ∧
      ∀ t ∈ Icc a b, ∃ H : E ≃ₜ E, ⇑H = place (z t) ∧
        LipschitzWith (stretch K a t) H ∧ LipschitzWith (stretch K a t) H.symm := by
  obtain ⟨z,h0,hz⟩ := exists_track hab (generator_lip h) (generator_time h) ((0,q) : Configuration E F)
  have hs : Solves law a b q z := ⟨h0,hz⟩
  exact ⟨z,hs,fun _ hy => unique (generator_lip h) hz hy.ode (h0.trans hy.init.symm),
    fun _ ht => slice_homeomorph (fun s hs' => h.space s hs' (z s))
      (actual_time h hs) (transported hs) ht⟩

/-- The uniform residual can be supplied point by point in material
space, even though the first output of the law is Eulerian. -/
structure Computation (law : ℝ → Configuration E F → Configuration E F)
    (a b : ℝ) (q : F) (y d : ℝ → Configuration E F) (δ ε : ℝ) : Prop where
  initial : dist (0,q) (y a) ≤ δ
  continuous : ContinuousOn y (Icc a b)
  derivative : ∀ s ∈ Ico a b, HasDerivWithinAt y (d s) (Ici s) s
  displacement : ∀ s ∈ Ico a b, ∀ p,
    dist ((d s).1 p) (speed law y s (place (y s) p)) ≤ ε
  internal : ∀ s ∈ Ico a b, dist (d s).2 (law s (y s)).2 ≤ ε

theorem computed_approx (hy : Computation law a b q y d δ ε) :
    Approx (evolution law) a b y d ε := by
  refine ⟨hy.continuous,hy.derivative,fun s hs => ?_⟩
  have hu := hy.internal s hs
  rw [Prod.dist_eq]
  exact max_le ((BoundedContinuousFunction.dist_le (dist_nonneg.trans hu)).mpr
    (hy.displacement s hs)) hu

theorem uniform_configuration (h : Regular law K L a b) (hz : Solves law a b q z)
    (hy : Computation law a b q y d δ ε) (ht : t ∈ Icc a b) :
    dist (z t) (y t) ≤ gronwallBound δ (K+L) ε (t-a) :=
  error (generator_lip h) hz.ode (computed_approx hy) (by rw [hz.init]; exact hy.initial) ht

theorem velocity_error (h : Regular law K L a b) (hz : Solves law a b q z)
    (hy : Computation law a b q y d δ ε) (ht : t ∈ Icc a b) (x : E) :
    dist (speed law z t x) (speed law y t x) ≤ L * gronwallBound δ (K+L) ε (t-a) := by
  have hb := (h.states t ht).dist_le_mul (z t) (y t)
  rw [Prod.dist_eq] at hb
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans ((le_max_left _ _).trans
    (hb.trans (mul_le_mul_of_nonneg_left (uniform_configuration h hz hy ht) L.coe_nonneg)))

/-- Compare at an Eulerian point by way of its exact label. Only the
reconstruction must have a spatial Lipschitz estimate. No smoothness
of the true internal field enters the bound. -/
theorem eulerian {W : Type*} [PseudoMetricSpace W] {M N : ℝ≥0} {η : ℝ}
    (f : F → E → W) (hf : ∀ p, LipschitzWith N (fun r => f r p))
    {w : E → W} (hw : LipschitzWith M w)
    (h : Regular law K L a b) (hz : Solves law a b q z)
    (hy : Computation law a b q y d δ ε) (ht : t ∈ Icc a b)
    (matchData : ∀ p, dist (f (y t).2 p) (w (place (y t) p)) ≤ η)
    (p : E) :
    dist (f (z t).2 p) (w (place (z t) p)) ≤
      (N + (M:ℝ)) * gronwallBound δ (K+L) ε (t-a) + η := by
  have hub := uniform_configuration h hz hy ht
  have hp := (positions _ _ p).trans hub
  rw [Prod.dist_eq] at hub
  have hq := ((hf p).dist_le_mul (z t).2 (y t).2).trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hub) N.coe_nonneg)
  have hr := (hw.dist_le_mul (place (y t) p) (place (z t) p)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans hp) M.coe_nonneg)
  exact (dist_triangle _ (f (y t).2 p) _).trans ((add_le_add hq
    ((dist_triangle _ (w (place (y t) p)) _).trans (add_le_add (matchData p) hr))).trans
      (by rw [add_mul]; linarith only))

open scoped symmDiff

theorem coupled_bounds [CompleteSpace E] (h : Regular law K L a b) (hz : Solves law a b q z)
    (hy : Computation law a b q y d δ ε) (ht : t ∈ Icc a b)
    (G : E ≃ₜ E) (hg : ⇑G = place (y t)) (S : Set E) :
    let R := gronwallBound δ (K+L) ε (t-a)
    let X := place (z t)
    X '' frontier S = frontier (X '' S) ∧
    hausdorffDist (frontier (X '' S)) (frontier (G '' S)) ≤ R ∧
    (X '' S) ∆ (G '' S) ⊆ band (G '' S) R ∧
    ∀ p, dist (X p) (G p) ≤ R := by
  intro R X
  obtain ⟨H,he,-,-⟩ := slice_homeomorph (fun s hs => h.space s hs (z s))
    (actual_time h hz) (transported hz) ht
  change ⇑H = ⇑X at he
  rw [← he]
  have hp : ∀ p, dist (H p) (G p) ≤ R := by
    rw [he,hg]
    exact fun p => (positions (z t) (y t) p).trans (uniform_configuration h hz hy ht)
  exact ⟨H.image_frontier _, frontier_distance hp S, disagreement hp, hp⟩

/- Variation of a distance to a material set. The labels may be
unbounded and the two individual placements need not be injective. -/
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem probe_shift (P : Set E) (x : E) (u v : Configuration E F) :
    infDist x (place u '' P) ≤ infDist x (place v '' P) + dist u v := by
  rcases P.eq_empty_or_nonempty with he | hn
  · simp [he,dist_nonneg]
  apply le_of_not_gt
  intro h
  obtain ⟨_,⟨p,hp,rfl⟩,hlt⟩ := (infDist_lt_iff (hn.image (place v))).mp
    (lt_sub_iff_add_lt.mpr h)
  have ha := infDist_le_dist_of_mem (x := x) (mem_image_of_mem (place u) hp)
  have hb := dist_triangle x (place v p) (place u p)
  have hc := positions v u p
  rw [dist_comm v u] at hc
  exact (not_lt.mpr ((ha.trans hb).trans (add_le_add (le_refl _) hc)))
    (lt_sub_iff_add_lt.mp hlt)

def control (S : Set E) (x e : E) (g : E →ᵇ E)
    (_ : ℝ) (u : Configuration E ℝ) : Configuration E ℝ :=
  (g + BoundedContinuousFunction.const E (u.2 • e),
    infDist x (place u '' frontier S))

omit [NormedSpace ℝ F] in
theorem control_regular (S : Set E) (x e : E) (he : ‖e‖ ≤ 1)
    (g : E →ᵇ E) (hg : LipschitzWith K g) :
    Regular (control S x e g) K 1 a b where
  space s _ u := by
    apply LipschitzWith.of_dist_le_mul
    intro p r
    change dist (g p + u.2 • e) (g r + u.2 • e) ≤ _
    rw [dist_add_right]
    exact hg.dist_le_mul p r
  states s _ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]
    apply max_le
    · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
      intro p
      change dist (g p + u.2 • e) (g p + v.2 • e) ≤ _
      rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Prod.dist_eq]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans
        (by rw [← dist_eq_norm]; exact le_max_right _ _)
    · rw [Real.dist_eq,abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add'.mpr (probe_shift _ _ u v),
        sub_le_iff_le_add'.mpr ((dist_comm v u) ▸ probe_shift _ _ v u)⟩
  time _ := continuousOn_const

/-- In this model the acceleration depends on distance to the moving
frontier itself. The uniform drift is an unknown state. -/
theorem controlled [CompleteSpace E] (S : Set E) (x e : E) (he : ‖e‖ ≤ 1)
    (g : E →ᵇ E) (hg : LipschitzWith K g) (hab : a ≤ b) (q : ℝ) :
    ∃ z, Solves (control S x e g) a b q z ∧
      (∀ y, Solves (control S x e g) a b q y → EqOn z y (Icc a b)) ∧
      (∀ p, ∀ s ∈ Icc a b, HasDerivWithinAt (trajectory z p)
        (g (trajectory z p s) + (z s).2 • e) (Icc a b) s) ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt (fun r => (z r).2)
        (infDist x (frontier (place (z s) '' S))) (Icc a b) s := by
  obtain ⟨z,hz,hu,hh⟩ := self_consistent (control_regular S x e he g hg) hab q
  refine ⟨z,hz,hu,(transported hz).track,?_⟩
  intro s hs
  obtain ⟨H,heq,-,-⟩ := hh s hs
  have eq : place (z s) '' frontier S = frontier (place (z s) '' S) := by
    rw [← heq]
    exact H.image_frontier _
  rw [← eq]
  exact (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt s (hz.ode s hs)

/- A sufficient test on a computed displacement. This is not required
of the exact flow, nor of maps already known to be homeomorphisms. -/
omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup F] in
theorem small_displacement [CompleteSpace E] {m : ℝ≥0} (hm : m < 1)
    (u : Configuration E F) (hu : LipschitzWith m u.1) :
    ∃ G : E ≃ₜ E, ⇑G = place u ∧
      ∀ x y, dist (G.symm x) (G.symm y) ≤ dist x y / (1 - (m:ℝ)) := by
  let f (x p : E) := x - u.1 p
  have hf (x : E) : ContractingWith m (f x) := by
    refine ⟨hm,LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    unfold f
    rw [dist_sub_left]
    exact hu.dist_le_mul _ _
  let g := fun x => ContractingWith.fixedPoint (f x) (hf x)
  have ht (x : E) : f x (g x) = g x := (hf x).fixedPoint_isFixedPt
  have left (p : E) : g (place u p) = p := by
    symm
    apply (hf (place u p)).fixedPoint_unique
    exact add_sub_cancel_right p _
  have right (x : E) : place u (g x) = x := (sub_eq_iff_eq_add.mp (ht x)).symm
  have bound (x y : E) : dist (g x) (g y) ≤ dist x y / (1 - (m:ℝ)) := by
    have he : dist (g x) (f y (g x)) = dist x y := by
      calc
        _ = dist (f x (g x)) (f y (g x)) := by rw [ht]
        _ = dist x y := dist_sub_right _ _ _
    simpa only [he] using (hf y).dist_le_of_fixedPoint (g x) (show Function.IsFixedPt
      (f y) (g y) from ht y)
  have hpos : 0 < 1 - (m:ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hm)
  have hg : LipschitzWith ⟨(1-(m:ℝ))⁻¹,by positivity⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    exact fun x y => (bound x y).trans (by rw [div_eq_inv_mul];exact le_rfl)
  exact ⟨⟨⟨place u,g,left,right⟩,(place u).continuous,hg.continuous⟩,rfl,bound⟩

theorem classify_phase [CompleteSpace E] {m : ℝ≥0} (hm : m < 1)
    (h : Regular law K L a b) (hz : Solves law a b q z)
    (hy : Computation law a b q y d δ ε) (ht : t ∈ Icc a b)
    (hs : LipschitzWith m (y t).1) (S : Set E) :
    let R := gronwallBound δ (K+L) ε (t-a)
    hausdorffDist (frontier (place (z t) '' S)) (frontier (place (y t) '' S)) ≤ R ∧
    ∀ x ∉ band (place (y t) '' S) R, x ∈ place (z t) '' S ↔ x ∈ place (y t) '' S := by
  intro R
  obtain ⟨G,hg,-⟩ := small_displacement hm (y t) hs
  have hq := (coupled_bounds h hz hy ht G hg S).2
  rw [hg] at hq
  refine ⟨hq.1,fun x hx => ?_⟩
  constructor
  · exact fun hp => by_contra fun hn => hx (hq.2.1 (mem_symmDiff.mpr (.inl ⟨hp,hn⟩)))
  · exact fun hp => by_contra fun hn => hx (hq.2.1 (mem_symmDiff.mpr (.inr ⟨hp,hn⟩)))

end Kasumi.Evolve.Feedback
end

/-! A fully specified approximation with a moving boundary and a
transverse shear, for a class of initial shapes rather than one mesh. -/
noncomputable section
namespace Kasumi.Evolve.Feedback.TestBody
open EvolveMotion Set Metric Coupled
open scoped NNReal BoundedContinuousFunction

def axis : Vec := Pi.single 0 1
def transverse : Vec := Pi.single 1 1
def uniform : Vec →ᵇ Vec := BoundedContinuousFunction.const Vec axis
def clip (r : ℝ) := min 1 (max (-1) r)
def shearVec (p : Vec) := (clip (p 2) / 2) • transverse

theorem unit_axis : ‖axis‖ = 1 := by simp [axis,Pi.norm_single]
theorem unit_transverse : ‖transverse‖ = 1 := by simp [transverse,Pi.norm_single]

theorem shear_lip : LipschitzWith (1/2) shearVec := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h : LipschitzWith 1 clip := (LipschitzWith.id.const_max (-1:ℝ)).const_min 1
  have b := h.dist_le_mul (p 2) (q 2)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← Pi.sub_apply] at b
  unfold shearVec
  rw [dist_eq_norm, ← sub_smul, norm_smul, unit_transverse, mul_one, ← sub_div,
    norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),dist_eq_norm]
  norm_num
  rw [Real.norm_eq_abs] at b
  linarith only [b.trans (norm_le_pi_norm (p-q) 2)]

def shear : Vec →ᵇ Vec :=
  BoundedContinuousFunction.ofNormedAddCommGroup shearVec shear_lip.continuous 1 (by
    intro p
    rw [shearVec,norm_smul,unit_transverse,mul_one,Real.norm_eq_abs,abs_le]
    have h : -1 ≤ clip (p 2) := le_min (by norm_num) (le_max_left _ _)
    have h' : clip (p 2) ≤ 1 := min_le_left _ _
    constructor <;> linarith)

def shift (s : ℝ) := s^2/2 - s^4/24 + s^6/720
def drift (s : ℝ) := s - s^3/6 + s^5/120 - s^7/5040
def rate (s : ℝ) := s - s^3/6 + s^5/120

def approx (s : ℝ) : Configuration Vec ℝ :=
  (s • shear + shift s • uniform, drift s)

def derivative (s : ℝ) : Configuration Vec ℝ :=
  (shear + rate s • uniform, 1-shift s)

theorem offset_deriv (s : ℝ) : HasDerivAt shift (rate s) s := by
  have h := hasDerivAt_id' s
  convert ((((h.pow 2).div_const 2).sub ((h.pow 4).div_const 24)).add
    ((h.pow 6).div_const 720)) using 1
  unfold rate
  norm_num
  ring

theorem drift_deriv (s : ℝ) : HasDerivAt drift (1-shift s) s := by
  have h := hasDerivAt_id' s
  convert (((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)).sub
    ((h.pow 7).div_const 5040)) using 1
  unfold shift
  norm_num
  ring

theorem time_derivative (s : ℝ) : HasDerivAt approx (derivative s) s := by
  have h := (((hasDerivAt_id' s).smul_const shear).add
    ((offset_deriv s).smul_const uniform)).prodMk (drift_deriv s)
  simpa only [one_smul] using h

theorem motion_formula (p : Vec) (s : ℝ) :
    place (approx s) p = p + (s • shearVec p + shift s • axis) := rfl

theorem transverse_fixed (p : Vec) (s : ℝ) : shear (place (approx s) p) = shear p := by
  change shearVec (place (approx s) p) = shearVec p
  simp +decide [motion_formula,shearVec,transverse,axis,Pi.single_apply]

theorem front_coordinate (p : Vec) (s : ℝ) :
    place (approx s) p 0 = p 0 + shift s := by
  simp +decide [motion_formula,shearVec,transverse,axis,Pi.single_apply]

theorem center_moved (s : ℝ) : place (approx s) 0 = shift s • axis := by
  simp [motion_formula,shearVec,clip]

variable {s : ℝ}

theorem offset_bound (hs : s ∈ Icc (0:ℝ) 1) : shift s ≤ 1 := by
  have hn := hs.1
  unfold shift
  have h2 : s^2 ≤ 1 := pow_le_one₀ hn hs.2
  have h6 : s^6 ≤ 1 := pow_le_one₀ hn hs.2
  linarith only [h2,h6,show 0 ≤ s^4 by positivity]

variable {S : Set Vec}

structure Supported (S : Set Vec) : Prop where
  touches : (0:Vec) ∈ frontier S
  behind : ∀ p ∈ frontier S, p 0 ≤ 0

theorem clearance (H : Supported S) (hs : s ∈ Icc (0:ℝ) 1) :
    infDist axis (place (approx s) '' frontier S) = 1-shift s := by
  have h0 := mem_image_of_mem (place (approx s)) H.touches
  apply le_antisymm
  · refine (infDist_le_dist_of_mem h0).trans ?_
    rw [center_moved,dist_eq_norm,← one_smul ℝ axis,smul_smul,mul_one,← sub_smul,
      norm_smul,unit_axis,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr (offset_bound hs))]
  · apply (le_infDist ⟨_,h0⟩).mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [dist_eq_norm]
    apply le_trans _ (norm_le_pi_norm _ 0)
    rw [Pi.sub_apply,front_coordinate,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have ha : axis 0 = 1 := by simp [axis]
    linarith only [ha,H.behind p hp]

def model (S : Set Vec) := control S axis axis shear

theorem well_defined (S : Set Vec) : Regular (model S) (1/2) 1 0 1 :=
  control_regular S axis axis unit_axis.le shear shear_lip

theorem scheme (H : Supported S) : Computation (model S) 0 1 0 approx derivative 0 (1/5040) where
  initial := by
    have ez : (approx 0).1 = 0 := by
      ext p j
      simp [approx,shift]
    have e : approx 0 = (0,0) := Prod.ext ez (by simp [approx,drift])
    rw [e,dist_self]
  continuous := (continuous_iff_continuousAt.mpr
    (fun s => (time_derivative s).continuousAt)).continuousOn
  derivative s _ := (time_derivative s).hasDerivWithinAt
  displacement s hs p := by
    change dist (shear p + rate s • axis)
      (shear (place (approx s) p) + drift s • axis) ≤ _
    rw [transverse_fixed,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit_axis,mul_one]
    have he : rate s - drift s = s^7/5040 := by unfold rate drift;ring
    have hn := hs.1
    rw [he,Real.norm_of_nonneg (by positivity : 0 ≤ s^7/5040)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hn hs.2.le) (by norm_num)
  internal s hs := by
    change dist (1-shift s) (infDist axis (place (approx s) '' frontier S)) ≤ _
    rw [clearance H (Ico_subset_Icc_self hs),dist_self]
    norm_num

theorem approx_lip (hs : s ∈ Icc (0:ℝ) 1) : LipschitzWith (1/2) (approx s).1 := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change dist (s • shearVec p + shift s • axis) (s • shearVec q + shift s • axis) ≤ _
  rw [dist_add_right,dist_smul₀,Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left dist_nonneg hs.2).trans (shear_lip.dist_le_mul p q)

theorem half_supported : Supported halfSpace := by
  have hc : IsClosed halfSpace := isClosed_le (continuous_apply _) continuous_const
  constructor
  · rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (show (0:Vec) ∈ halfSpace by change (0:ℝ) ≤ 0; exact le_rfl),Metric.mem_closure_iff.mpr ?_⟩
    intro r hr
    refine ⟨(r/2) • axis,?_,?_⟩
    · change ¬ ((r/2) • axis) 0 ≤ 0
      simp [axis,hr]
    · rw [dist_zero_left,norm_smul,unit_axis,mul_one,Real.norm_of_nonneg (by positivity)]
      linarith
  · exact fun _ hp => hc.frontier_subset hp

theorem certified_radius (hs : s ∈ Icc (0:ℝ) 1) :
    gronwallBound 0 (↑((1/2:ℝ≥0)+1)) (1/5040) (s-0) ≤ 1/2000 := by
  have h : Real.exp (1/2) ≤ 33/20 := by
    refine (Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he : Real.exp ((1/2+1)*s) ≤ (33/20)^3 := by
    refine (Real.exp_le_exp.mpr
      (show (1/2+1)*s ≤ (3:ℕ)*(1/2:ℝ) by push_cast;linarith only [hs.2])).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h _
  push_cast
  rw [gronwallBound_of_K_ne_0 (by norm_num),sub_zero]
  linarith only [he]

def Bound (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (s : ℝ) :=
  let X := place (z s)
  let Y := place (approx s)
  let R : ℝ := 1/2000
  (∀ p, dist (X p) (Y p) ≤ R) ∧
  dist (z s).2 (drift s) ≤ R ∧
  (∀ x, dist (speed (model S) z s x) (shear x + drift s • axis) ≤ R) ∧
  hausdorffDist (frontier (X '' S)) (frontier (Y '' S)) ≤ R ∧
  ∀ x ∉ band (Y '' S) R, x ∈ X '' S ↔ x ∈ Y '' S

theorem guarantee (H : Supported S) :
    ∃ z, Solves (model S) 0 1 0 z ∧
      (∀ y, Solves (model S) 0 1 0 y → EqOn z y (Icc 0 1)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, Bound S z s := by
  have h := well_defined S
  obtain ⟨z,hz,hu,-⟩ := self_consistent h zero_le_one 0
  refine ⟨z,hz,hu,fun s hs => ?_⟩
  have hr := certified_radius hs
  have hb := (uniform_configuration h hz (scheme H) hs).trans hr
  have hd := hb
  rw [Prod.dist_eq] at hd
  obtain ⟨hm,he⟩ := classify_phase (by rw [← NNReal.coe_lt_one];norm_num : (1/2:ℝ≥0) < 1) h hz (scheme H)
    hs (approx_lip hs) S
  refine ⟨fun p => (positions _ _ p).trans hb,(le_max_right _ _).trans hd,?_,
    hm.trans hr,fun x hx => he x ?_⟩
  · intro x
    have hv := velocity_error h hz (scheme H) hs x
    rw [NNReal.coe_one,one_mul] at hv
    exact hv.trans hr
  · rintro ⟨p,hp,hh⟩
    exact hx ⟨p,hp,hh.trans hr⟩

variable {z : ℝ → Configuration Vec ℝ}

theorem anchored {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) t)
    (hs : s ∈ Icc (0:ℝ) 1) : f s = f 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf (C := 0)
    (fun t ht => norm_zero.le) s hs
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem exact_third (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    (p : Vec) : place (z s) p 2 = p 2 := by
  have h := transported hz
  suffices trajectory z p s 2 = trajectory z p 0 2 by rw [h.init] at this; exact this
  apply anchored (f := fun t => trajectory z p t 2) _ hs
  intro t ht
  have hd := hasDerivWithinAt_pi.mp (h.track p t ht) 2
  refine hd.congr_deriv ?_
  change (shearVec (place (z t) p) + (z t).2 • axis) 2 = 0
  simp +decide [shearVec,transverse,axis,Pi.single_apply]

theorem rigid_offset (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    (p : Vec) : place (z s) p = p + s • shearVec p + place (z s) 0 := by
  let f := fun t => trajectory z p t - trajectory z 0 t - t • shearVec p
  have h := transported hz
  have h0 : f 0 = p := by simp [f,h.init]
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f 0 (Icc 0 1) t := by
    have he (x : Vec) : shearVec (place (z t) x) = shearVec x := by
      rw [shearVec,shearVec,exact_third hz ht]
    have hc : shearVec 0 = 0 := by simp [shearVec,clip]
    refine (((h.track p t ht).sub (h.track 0 t ht)).sub
      ((hasDerivAt_id' t).smul_const (shearVec p)).hasDerivWithinAt).congr_deriv ?_
    change shearVec (place (z t) p) + (z t).2 • axis -
      (shearVec (place (z t) 0) + (z t).2 • axis) - (1:ℝ) • shearVec p = 0
    rw [he,he,hc]
    abel_nf
    simp
  exact sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp ((anchored hf hs).trans h0))

def tangential (s : ℝ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.id ℝ Vec + (ContinuousLinearMap.proj (2:Axis)).smulRight
    ((s/2) • transverse)

def configuration (z : ℝ → Configuration Vec ℝ) (s : ℝ) (p : Vec) := place (z s) p

theorem shear_gradient {u : Vec → Vec} {c p : Vec}
    (he : ∀ x, u x = x + s • shearVec x + c) (hp : |p 2| < 1) :
    HasFDerivAt u (tangential s) p := by
  have hd := (tangential s).hasFDerivAt (x := p)
  apply (hd.add_const c).congr_of_eventuallyEq
  filter_upwards [((continuous_apply 2).abs.continuousAt.eventually
    (gt_mem_nhds hp))] with x hx
  change |x 2| < 1 at hx
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  have hx' : clip (x 2) = x 2 := by rw [clip,max_eq_right hl.le,min_eq_right hr.le]
  rw [he,shearVec,hx']
  change x + s • (x 2 / 2) • transverse + c =
    x + x 2 • (s/2) • transverse + c
  rw [smul_smul,smul_smul,show s*(x 2/2) = x 2*(s/2) by ring]

theorem strain (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    {p : Vec} (hp : |p 2| < 1) :
    Solid.gradient (configuration z) s p = Solid.gradient (configuration approx) s p ∧
    Solid.gradient (configuration z) s p 1 2 = s/2 ∧
    jac (Solid.gradient (configuration z) s p) = 1 := by
  have hd : HasFDerivAt (configuration z s) (tangential s) p :=
    shear_gradient (rigid_offset hz hs) hp
  have ha : HasFDerivAt (configuration approx s) (tangential s) p := by
    refine shear_gradient (c := shift s • axis) ?_ hp
    intro x
    rw [configuration,motion_formula,add_assoc]
  unfold Solid.gradient
  rw [hd.fderiv,ha.fderiv]
  simp +decide [tangential,transverse,Pi.single_apply,jac,Matrix.det_fin_three]

end Kasumi.Evolve.Feedback.TestBody
end

/-! Eulerian mass transport for a sheared material phase. -/
noncomputable section
namespace Kasumi.Evolve.Feedback.Transport
open Coupled EvolveMotion TestBody MeasureTheory Set Filter
open scoped Topology NNReal BoundedContinuousFunction

def warp (s : ℝ) (c p : Vec) := p + s • shearVec p + c

theorem shift_layer (s : ℝ) (p : Vec) :
    shearVec (p + s • shearVec p) = shearVec p ∧
    shearVec (p - s • shearVec p) = shearVec p := by
  simp +decide [shearVec,transverse,Pi.single_apply]

def warpMap (s : ℝ) (c : Vec) : Vec ≃ₜ Vec where
  toFun := warp s c
  invFun x := (x - c) - s • shearVec (x-c)
  left_inv p := by
    simp only [warp,add_sub_cancel_right,(shift_layer s p).1]
  right_inv x := by
    simp only [warp,(shift_layer s (x-c)).2,sub_add_cancel]
  continuous_toFun := (continuous_id.add (continuous_const.smul shear_lip.continuous)).add
    continuous_const
  continuous_invFun := (continuous_id.sub continuous_const).sub
    (continuous_const.smul (shear_lip.continuous.comp (continuous_id.sub continuous_const)))

theorem shear_volume (s : ℝ) :
    MeasurePreserving (fun p => p + s • shearVec p) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  let b : Fin 2 → ℝ := fun j => transverse (Fin.succAbove (2 : Axis) j)
  let f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) :=
    fun z => (z.1, z.2 + s • (clip z.1 / 2) • b)
  have hf : MeasurePreserving f := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun r y => y + s • (clip r / 2) • b) ?_ ?_
    · have hc : Continuous clip := (LipschitzWith.id.const_max (-1:ℝ)).const_min 1 |>.continuous
      exact (continuous_snd.add (continuous_const.smul
        (((hc.comp continuous_fst).div_const 2).smul continuous_const))).measurable
    exact Eventually.of_forall fun r =>
      (measurePreserving_add_right volume (s • (clip r / 2) • b)).map_eq
  have eq : (fun p => p + s • shearVec p) = e.symm ∘ f ∘ e := by
    funext p
    apply e.injective
    rw [Function.comp_apply,e.apply_symm_apply]
    apply Prod.ext
    · change (p + s • shearVec p) 2 = p 2
      simp +decide [shearVec,transverse,Pi.single_apply]
    · funext j
      rfl
  rw [eq]
  exact (he.symm e).comp (hf.comp he)

theorem preserves (s : ℝ) (c : Vec) : MeasurePreserving (warpMap s c) :=
  (measurePreserving_add_right volume c).comp (shear_volume s)

variable {U S : Set Vec} {s : ℝ} {z : ℝ → Configuration Vec ℝ}

theorem warp_measure (h : MeasurableSet U) (s : ℝ) (c : Vec) :
    volume (warpMap s c '' U) = volume U := by
  have he : MeasurableEmbedding (warpMap s c) := (warpMap s c).toMeasurableEquiv.measurableEmbedding
  have hv := (preserves s c).measure_preimage (he.measurableSet_image' h).nullMeasurableSet
  rwa [Set.preimage_image_eq _ he.injective,eq_comm] at hv

theorem warp_integral (h : MeasurableSet U) (s : ℝ) (c : Vec) (f : Vec → ℝ) :
    (∫ x in warpMap s c '' U, f x) = ∫ p in U, f (warpMap s c p) := by
  have he : MeasurableEmbedding (warpMap s c) := (warpMap s c).toMeasurableEquiv.measurableEmbedding
  have hv := (preserves s c).restrict_preimage (he.measurableSet_image' h)
  rw [Set.preimage_image_eq _ he.injective] at hv
  exact (hv.integral_comp he f).symm

theorem exact_warp (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1) :
    ⇑(place (z s)) = warpMap s (place (z s) 0) := funext (rigid_offset hz hs)

theorem approx_warp (s : ℝ) :
    ⇑(place (approx s)) = warpMap s (shift s • axis) := by
  funext p
  rw [motion_formula]
  exact (add_assoc _ _ _).symm

variable {φ : ℝ × Vec → ℝ} {m : Vec → ℝ}

def force (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (t : ℝ) :=
  Metric.infDist axis (frontier (place (z t) '' S)) • axis

theorem force_eq (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1) :
    force S z s = ((model S s (z s)).2) • axis := by
  unfold force
  have he := (warpMap s (place (z s) 0)).image_frontier S
  rw [← exact_warp hz hs] at he
  rw [← he]
  rfl

theorem force_cont (hz : Solves (model S) 0 1 0 z) : ContinuousOn (force S z) (Icc 0 1) := by
  have hj : ContinuousOn (fun u : Configuration Vec ℝ × ℝ => model S u.2 u.1)
      (univ ×ˢ Icc 0 1) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ 1 (fun p _ => (well_defined S).time p)
      (fun s hs => ((well_defined S).states s hs).lipschitzOnWith)
  have hc : ContinuousOn (fun s => model S s (z s)) (Icc 0 1) :=
    hj.comp ((exact_track hz.ode).cont.prodMk continuousOn_id) (fun _ hs => ⟨trivial,hs⟩)
  exact (hc.snd.smul (continuousOn_const (c := axis))).congr (fun _ ht => force_eq hz ht)

theorem acceleration (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1) (p : Vec) :
    HasDerivWithinAt (fun t => speed (model S) z t (place (z t) p)) (force S z s)
      (Icc 0 1) s := by
  have hv : EqOn (fun t => speed (model S) z t (place (z t) p))
      (fun t => shearVec p + (z t).2 • axis) (Icc 0 1) := by
    intro t ht
    change shearVec (place (z t) p) + (z t).2 • axis = _
    rw [shearVec,exact_third hz ht]
    rfl
  rw [force_eq hz hs]
  have hd : HasDerivWithinAt (fun t => (z t).2) (model S s (z s)).2 (Icc 0 1) s :=
    (ContinuousLinearMap.snd ℝ (Vec →ᵇ Vec) ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hz.ode s hs)
  exact ((hd.smul_const axis).const_add (shearVec p)).congr hv (hv hs)

def density (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (φ : ℝ × Vec → ℝ)
    (m : Vec → ℝ) (t : ℝ) (x : Vec) := φ (t,x) * m (speed (model S) z t x)

def source (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (φ : ℝ × Vec → ℝ)
    (m : Vec → ℝ) (t : ℝ) (x : Vec) :=
  let v := speed (model S) z t x
  fderiv ℝ φ (t,x) (1,v) * m v + φ (t,x) * fderiv ℝ m v (force S z t)

def pulled (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (φ : ℝ × Vec → ℝ)
    (m : Vec → ℝ) (t : ℝ) (p : Vec) := source S z φ m t (place (z t) p)

theorem path_cont (hz : Solves (model S) 0 1 0 z) :
    ContinuousOn (fun p : ℝ × Vec => place (z p.1) p.2) (Icc 0 1 ×ˢ univ) := by
  have h := joint_continuous (fun t ht => (well_defined S).space t ht (z t)) (transported hz)
  exact h.comp continuous_swap.continuousOn (fun _ hp => ⟨trivial,hp.1⟩)

theorem speed_cont (hz : Solves (model S) 0 1 0 z) :
    ContinuousOn (fun p : ℝ × Vec => speed (model S) z p.1 (place (z p.1) p.2))
      (Icc 0 1 ×ˢ univ) := by
  have hb := path_cont hz
  exact (shear_lip.continuous.comp_continuousOn hb).add
      ((((exact_track hz.ode).cont.snd).comp continuous_fst.continuousOn
        (fun _ hp => hp.1)).smul continuousOn_const)

theorem pulled_cont (hz : Solves (model S) 0 1 0 z) (hφ : ContDiff ℝ 1 φ)
    (hm : ContDiff ℝ 1 m) :
    ContinuousOn (Function.uncurry (pulled S z φ m)) (Icc 0 1 ×ˢ univ) := by
  have hb := path_cont hz
  have hj := continuous_fst.continuousOn.prodMk hb
  have hv := speed_cont hz
  have hf : ContinuousOn (fun p : ℝ × Vec => force S z p.1) (Icc 0 1 ×ˢ univ) :=
    (force_cont hz).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact ((((hφ.continuous_fderiv le_rfl).comp_continuousOn hj).clm_apply
    (continuousOn_const.prodMk hv)).mul (hm.continuous.comp_continuousOn hv)).add
      ((hφ.continuous.comp_continuousOn hj).mul
        (((hm.continuous_fderiv le_rfl).comp_continuousOn hv).clm_apply hf))

theorem pulled_change (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m) (p : Vec) :
    (∫ t in (0:ℝ)..s, pulled S z φ m t p) =
      density S z φ m s (place (z s) p) - density S z φ m 0 p := by
  have h := transported hz
  let f := fun t => density S z φ m t (trajectory z p t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt f (pulled S z φ m t p) (Icc 0 1) t := by
    have dφ := (hφ.differentiable le_rfl _).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (h.track p t ht))
    have dm := (hm.differentiable le_rfl _).hasFDerivAt.comp_hasDerivWithinAt t
      (acceleration hz ht p)
    exact dφ.mul dm
  have ha : Icc (0:ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2
  have hf : ContinuousOn f (Icc 0 s) :=
    fun t ht => ((hd t (ha ht)).mono ha).continuousWithinAt
  have hc : ContinuousOn (fun t => pulled S z φ m t p) (Icc 0 s) :=
    (pulled_cont hz hφ hm).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ha ht,trivial⟩)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf
    (fun t ht => ((hd t (ha (Ioo_subset_Icc_self ht))).mono ha).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) (hc.intervalIntegrable_of_Icc hs.1)
  unfold f at e
  rw [h.init] at e
  exact e

theorem can_integrate (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    (hk : IsCompact (closure U)) (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m) :
    Integrable (Function.uncurry (pulled S z φ m))
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict U)) := by
  rw [Measure.prod_restrict]
  have e : Icc (0:ℝ) s ×ˢ closure U ⊆ Icc 0 1 ×ˢ univ := Set.prod_mono
    (Icc_subset_Icc_right hs.2) (subset_univ _)
  exact (((pulled_cont hz hφ hm).mono e).integrableOn_compact
    (isCompact_Icc.prod hk)).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_closure)

theorem density_cont (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m)
    (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (s : ℝ) :
    Continuous (density S z φ m s) :=
  (hφ.continuous.comp (continuous_const.prodMk continuous_id)).mul
    (hm.continuous.comp (model S s (z s)).1.continuous)

theorem exact_integral (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    (h : MeasurableSet U) (f : Vec → ℝ) :
    (∫ x in place (z s) '' U, f x) = ∫ p in U, f (place (z s) p) := by
  rw [exact_warp hz hs]
  exact warp_integral h _ _ f

/-- A balance with explicit endpoint traces. Taking constants, coordinate
projections or quadratic moments gives mass, momentum or kinetic energy. -/
theorem moment_balance (hz : Solves (model S) 0 1 0 z) (hs : s ∈ Icc (0:ℝ) 1)
    (h : MeasurableSet U) (hk : IsCompact (closure U))
    (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m) :
    IntegrableOn (fun t => ∫ x in place (z t) '' U, source S z φ m t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in place (z t) '' U, source S z φ m t x) =
      (∫ x in place (z s) '' U, density S z φ m s x) - ∫ x in U, density S z φ m 0 x := by
  have hi := can_integrate hz hs hk hφ hm
  have he : EqOn (fun t => ∫ x in place (z t) '' U, source S z φ m t x)
      (fun t => ∫ p in U, pulled S z φ m t p) (Ioc 0 s) :=
    fun t ht => exact_integral hz ⟨ht.1.le,ht.2.trans hs.2⟩ h _
  have hj : IntegrableOn (fun t => ∫ p in U, pulled S z φ m t p) (Ioc 0 s) :=
    hi.integral_prod_left
  have hf : IntegrableOn (fun p => density S z φ m s (place (z s) p)) U :=
    (((density_cont hφ hm S z s).comp (place (z s)).continuous).continuousOn.integrableOn_compact hk).mono_set subset_closure
  have hg : IntegrableOn (density S z φ m 0) U :=
    ((density_cont hφ hm S z 0).continuousOn.integrableOn_compact hk).mono_set subset_closure
  refine ⟨hj.congr_fun he.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_integral_swap hi,
    exact_integral hz hs h,← integral_sub hf hg]
  apply setIntegral_congr_fun h
  intro p _
  have hchange := pulled_change hz hs hφ hm p
  rw [intervalIntegral.integral_of_le hs.1] at hchange
  exact hchange

def pair (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (s : ℝ) (p : Vec) :=
  let x := place (z s) p
  (x,speed (model S) z s x)

theorem pair_bound (H : Supported S) (hz : Solves (model S) 0 1 0 z)
    (hs : s ∈ Icc (0:ℝ) 1) (p : Vec) :
    dist (pair S z s p) (pair S approx s p) ≤ 1/2000 := by
  have hb := (uniform_configuration (well_defined S) hz (scheme H) hs).trans (certified_radius hs)
  unfold pair
  rw [Prod.dist_eq]
  refine max_le ((positions _ _ p).trans hb) ?_
  change dist (shearVec (place (z s) p) + (z s).2 • axis)
    (shear (place (approx s) p) + (approx s).2 • axis) ≤ _
  have he : shearVec (place (z s) p) = shearVec p := by rw [shearVec,shearVec,exact_third hz hs]
  rw [he,transverse_fixed]
  change dist (shearVec p + (z s).2 • axis) (shearVec p + (approx s).2 • axis) ≤ _
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit_axis,mul_one,← dist_eq_norm]
  rw [Prod.dist_eq] at hb
  exact (le_max_right _ _).trans hb

def moment (S U : Set Vec) (z : ℝ → Configuration Vec ℝ) (s : ℝ) (f : Vec × Vec → ℝ) :=
  ∫ x in place (z s) '' U, f (x,speed (model S) z s x)

theorem paired_integrable (S : Set Vec) (z : ℝ → Configuration Vec ℝ) (s : ℝ)
    (hk : IsCompact (closure U)) {f : Vec × Vec → ℝ} (hf : Continuous f) :
    IntegrableOn (fun p => f (pair S z s p)) U := by
  have hp := (place (z s)).continuous
  have hv : Continuous (speed (model S) z s) := (model S s (z s)).1.continuous
  exact ((hf.comp (hp.prodMk (hv.comp hp))).continuousOn.integrableOn_compact hk).mono_set
    subset_closure

theorem moment_estimate (hz : Solves (model S) 0 1 0 z)
    (hs : s ∈ Icc (0:ℝ) 1) (h : MeasurableSet U) (hk : IsCompact (closure U))
    {f : Vec × Vec → ℝ} {r : ℝ} (hf : Continuous f)
    (bound : ∀ p ∈ U, |f (pair S z s p) - f (pair S approx s p)| ≤ r) :
    |moment S U z s f - moment S U approx s f| ≤ r * volume.real U := by
  have hu : volume U < ⊤ := (measure_mono subset_closure).trans_lt hk.measure_lt_top
  have he : moment S U z s f = ∫ p in U, f (pair S z s p) := exact_integral hz hs h _
  have ha : moment S U approx s f = ∫ p in U, f (pair S approx s p) := by
    unfold moment pair
    rw [approx_warp]
    exact warp_integral h s _ (fun x => f (x,speed (model S) approx s x))
  rw [he,ha,← integral_sub (paired_integrable S z s hk hf)
    (paired_integrable S approx s hk hf),← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hu
  intro p hp
  exact (Real.norm_eq_abs _).le.trans (bound p hp)

theorem moment_error (H : Supported S) (hz : Solves (model S) 0 1 0 z)
    (hs : s ∈ Icc (0:ℝ) 1) (h : MeasurableSet U) (hk : IsCompact (closure U))
    {f : Vec × Vec → ℝ} {M : ℝ≥0} (hf : LipschitzWith M f) :
    |moment S U z s f - moment S U approx s f| ≤ ↑M * (1/2000) * volume.real U :=
  moment_estimate hz hs h hk hf.continuous (fun p _ =>
    (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (pair_bound H hz hs p) M.coe_nonneg))

end Kasumi.Evolve.Feedback.Transport
end

noncomputable section
namespace Kasumi.Evolve.Feedback.Equations
open Coupled EvolveMotion TestBody Transport MeasureTheory Set
open scoped NNReal

def kinetic (v : Vec) := (∑ j, (v j)^2) / 2

theorem kinetic_c1 : ContDiff ℝ 1 kinetic := by
  exact (ContDiff.sum (s := Finset.univ)
    (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)).div_const 2

theorem kinetic_work (v w : Vec) : fderiv ℝ kinetic v w = ∑ j, v j * w j := by
  have h (j : Axis) : HasDerivAt (fun t : ℝ => (v + t • w) j ^ 2)
      (2 * (v j) * w j) 0 := by
    simpa [Pi.add_apply] using ((((hasDerivAt_id' (0:ℝ)).mul_const (w j)).const_add
      (v j)).pow 2)
  have hm := (HasDerivAt.sum (u := Finset.univ) (fun j _ => h j)).div_const 2
  have hd := (kinetic_c1.differentiable le_rfl v).hasFDerivAt.hasLineDerivAt w
  have e := HasDerivAt.unique hd hm
  rw [e, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Distributional transport on the moving image of U, including
both time traces. The feedback set S can differ from the tested parcel U. -/
def Balance (S U : Set Vec) (z : ℝ → Configuration Vec ℝ) (m : Vec → ℝ)
    (b : Vec → Vec → ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ φ : ℝ × Vec → ℝ, ContDiff ℝ 1 φ →
    let v := speed (model S) z
    let W := fun t => place (z t) '' U
    let r := fun t x => fderiv ℝ φ (t,x) (1,v t x) * m (v t x)
      + φ (t,x) * b (v t x) (force S z t)
    IntegrableOn (fun t => ∫ x in W t, r t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, r t x) =
      (∫ x in W s, φ (s,x) * m (v s x)) - ∫ p in U, φ (0,p) * m (shearVec p)

structure Pressureless (S U : Set Vec) (z : ℝ → Configuration Vec ℝ) : Prop where
  mass : Balance S U z (fun _ => 1) (fun _ _ => 0)
  momentum : ∀ j : Axis, Balance S U z (fun v => v j) (fun _ w => w j)
  energy : Balance S U z kinetic (fun v w => ∑ j, v j * w j)

variable {S U : Set Vec} {z : ℝ → Configuration Vec ℝ}

theorem balance_of_c1 (hz : Solves (model S) 0 1 0 z)
    (h : MeasurableSet U) (hk : IsCompact (closure U))
    {m : Vec → ℝ} (hm : ContDiff ℝ 1 m)
    {b : Vec → Vec → ℝ} (hb : ∀ v w, fderiv ℝ m v w = b v w) :
    Balance S U z m b := by
  have h0 : speed (model S) z 0 = shearVec := by
    funext p
    rw [speed,hz.init]
    change shearVec p + (0:ℝ) • axis = _
    simp
  intro s hs φ hφ
  have hh := moment_balance hz hs h hk hφ hm
  simp only [source,density,hb,h0] at hh
  exact hh

theorem pressureless (hz : Solves (model S) 0 1 0 z)
    (h : MeasurableSet U) (hk : IsCompact (closure U)) :
    Pressureless S U z where
  mass := balance_of_c1 hz h hk contDiff_const (by simp)
  momentum j := balance_of_c1 hz h hk (contDiff_apply ℝ ℝ j) (by
    intro v w
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j v).fderiv]
    rfl)
  energy := balance_of_c1 hz h hk kinetic_c1 kinetic_work

theorem coupled_solution (S : Set Vec) :
    ∃ z, Solves (model S) 0 1 0 z ∧
      (∀ y, Solves (model S) 0 1 0 y → EqOn z y (Icc 0 1)) ∧
      (∀ U, MeasurableSet U → ∀ t ∈ Icc (0:ℝ) 1,
        volume (place (z t) '' U) = volume U) ∧
      (∀ U, MeasurableSet U → IsCompact (closure U) → Pressureless S U z) ∧
      (Supported S → ∀ t ∈ Icc (0:ℝ) 1, Bound S z t) := by
  obtain ⟨z,hz,hu,-⟩ := self_consistent (well_defined S) zero_le_one 0
  refine ⟨z,hz,hu,?_,fun _ h hk => pressureless hz h hk,?_⟩
  · intro U h t ht
    rw [exact_warp hz ht,warp_measure h]
  · intro H t ht
    obtain ⟨y,hy,-,hb⟩ := guarantee H
    have hi : z t = y t := hu y hy ht
    unfold Bound
    have hv : speed (model S) z t = speed (model S) y t := by
      funext x
      simp only [speed,hi]
    rw [hi,hv]
    exact hb t ht

variable {s : ℝ}

theorem drift_bound (hs : s ∈ Icc (0:ℝ) 1) : |drift s| ≤ 1 := by
  have hn := hs.1
  have h3 : s^3 ≤ 1 := pow_le_one₀ hn hs.2
  have h7 : s^7 ≤ 1 := pow_le_one₀ hn hs.2
  have h5 : s^5 ≤ s^3 := pow_le_pow_of_le_one hn hs.2 (by decide)
  unfold drift
  rw [abs_le]
  constructor
  · linarith only [hn,h3,h7,show 0 ≤ s^5 by positivity]
  · linarith only [hs.2,h5,show 0 ≤ s^3 by positivity,show 0 ≤ s^7 by positivity]

theorem energy_scalar {a c : ℝ} (hc : |c| ≤ 1) (hd : |a-c| ≤ 1/2000) :
    |(a^2-c^2)/2| ≤ 4001/8000000 := by
  have hb : |a+c| ≤ 1/2000+2 := by
    rw [show a+c = a-c+(c+c) by ring]
    exact (abs_add_le _ _).trans (add_le_add hd
      ((abs_add_le _ _).trans (by linarith only [hc])))
  rw [abs_div,sq_sub_sq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul hb hd (abs_nonneg (a-c)) (by norm_num)]

theorem kinetic_pair (H : Supported S) (hz : Solves (model S) 0 1 0 z)
    (hs : s ∈ Icc (0:ℝ) 1) (p : Vec) :
    |kinetic (pair S z s p).2 - kinetic (pair S approx s p).2| ≤ 4001/8000000 := by
  have hc := (uniform_configuration (well_defined S) hz (scheme H) hs).trans
    (certified_radius hs)
  rw [Prod.dist_eq] at hc
  have hd : |(z s).2 - drift s| ≤ 1/2000 := (le_max_right _ _).trans hc
  have he : shearVec (place (z s) p) = shearVec p := by rw [shearVec,shearVec,exact_third hz hs]
  change |kinetic (shearVec (place (z s) p) + (z s).2 • axis) -
    kinetic (shear (place (approx s) p) + drift s • axis)| ≤ _
  rw [he,transverse_fixed]
  have e (a : ℝ) : kinetic (shearVec p + a • axis) =
      (a^2 + (clip (p 2)/2)^2)/2 := by
    simp +decide [kinetic,Fin.sum_univ_three,axis,shearVec,transverse,Pi.single_apply]
  change |kinetic (shearVec p + (z s).2 • axis) - kinetic (shearVec p + drift s • axis)| ≤ _
  rw [e,e,← sub_div,add_sub_add_right_eq_sub]
  exact energy_scalar (drift_bound hs) hd

theorem kinetic_error (H : Supported S) (hz : Solves (model S) 0 1 0 z)
    (hs : s ∈ Icc (0:ℝ) 1) (h : MeasurableSet U) (hk : IsCompact (closure U)) :
    |moment S U z s (fun x => kinetic x.2) - moment S U approx s (fun x => kinetic x.2)|
      ≤ (4001/8000000) * volume.real U :=
  moment_estimate hz hs h hk (kinetic_c1.continuous.comp continuous_snd)
    (fun p _ => kinetic_pair H hz hs p)

end Kasumi.Evolve.Feedback.Equations
end

#print axioms Kasumi.Evolve.Feedback.ball_crossing
#print axioms Kasumi.Evolve.Feedback.disagreement
#print axioms Kasumi.Evolve.Feedback.outside_band
#print axioms Kasumi.Evolve.Feedback.phase_measure
#print axioms Kasumi.Evolve.Feedback.frontier_distance
#print axioms Kasumi.Evolve.Feedback.translation_dist
#print axioms Kasumi.Evolve.Feedback.translated_half
#print axioms Kasumi.Evolve.Feedback.jump_strip
#print axioms Kasumi.Evolve.Feedback.jump_positive
#print axioms Kasumi.Evolve.Feedback.sharp_jump
#print axioms Kasumi.Evolve.Feedback.positions
#print axioms Kasumi.Evolve.Feedback.generator_lip
#print axioms Kasumi.Evolve.Feedback.generator_time
#print axioms Kasumi.Evolve.Feedback.transported
#print axioms Kasumi.Evolve.Feedback.actual_time
#print axioms Kasumi.Evolve.Feedback.self_consistent
#print axioms Kasumi.Evolve.Feedback.computed_approx
#print axioms Kasumi.Evolve.Feedback.uniform_configuration
#print axioms Kasumi.Evolve.Feedback.velocity_error
#print axioms Kasumi.Evolve.Feedback.eulerian
#print axioms Kasumi.Evolve.Feedback.coupled_bounds
#print axioms Kasumi.Evolve.Feedback.probe_shift
#print axioms Kasumi.Evolve.Feedback.control_regular
#print axioms Kasumi.Evolve.Feedback.controlled
#print axioms Kasumi.Evolve.Feedback.small_displacement
#print axioms Kasumi.Evolve.Feedback.classify_phase
#print axioms Kasumi.Evolve.Feedback.TestBody.unit_axis
#print axioms Kasumi.Evolve.Feedback.TestBody.unit_transverse
#print axioms Kasumi.Evolve.Feedback.TestBody.shear_lip
#print axioms Kasumi.Evolve.Feedback.TestBody.offset_deriv
#print axioms Kasumi.Evolve.Feedback.TestBody.drift_deriv
#print axioms Kasumi.Evolve.Feedback.TestBody.time_derivative
#print axioms Kasumi.Evolve.Feedback.TestBody.motion_formula
#print axioms Kasumi.Evolve.Feedback.TestBody.transverse_fixed
#print axioms Kasumi.Evolve.Feedback.TestBody.front_coordinate
#print axioms Kasumi.Evolve.Feedback.TestBody.center_moved
#print axioms Kasumi.Evolve.Feedback.TestBody.offset_bound
#print axioms Kasumi.Evolve.Feedback.TestBody.clearance
#print axioms Kasumi.Evolve.Feedback.TestBody.well_defined
#print axioms Kasumi.Evolve.Feedback.TestBody.scheme
#print axioms Kasumi.Evolve.Feedback.TestBody.approx_lip
#print axioms Kasumi.Evolve.Feedback.TestBody.half_supported
#print axioms Kasumi.Evolve.Feedback.TestBody.certified_radius
#print axioms Kasumi.Evolve.Feedback.TestBody.guarantee
#print axioms Kasumi.Evolve.Feedback.TestBody.anchored
#print axioms Kasumi.Evolve.Feedback.TestBody.exact_third
#print axioms Kasumi.Evolve.Feedback.TestBody.rigid_offset
#print axioms Kasumi.Evolve.Feedback.TestBody.shear_gradient
#print axioms Kasumi.Evolve.Feedback.TestBody.strain
#print axioms Kasumi.Evolve.Feedback.Transport.shift_layer
#print axioms Kasumi.Evolve.Feedback.Transport.shear_volume
#print axioms Kasumi.Evolve.Feedback.Transport.preserves
#print axioms Kasumi.Evolve.Feedback.Transport.warp_measure
#print axioms Kasumi.Evolve.Feedback.Transport.warp_integral
#print axioms Kasumi.Evolve.Feedback.Transport.exact_warp
#print axioms Kasumi.Evolve.Feedback.Transport.approx_warp
#print axioms Kasumi.Evolve.Feedback.Transport.force_eq
#print axioms Kasumi.Evolve.Feedback.Transport.force_cont
#print axioms Kasumi.Evolve.Feedback.Transport.acceleration
#print axioms Kasumi.Evolve.Feedback.Transport.path_cont
#print axioms Kasumi.Evolve.Feedback.Transport.speed_cont
#print axioms Kasumi.Evolve.Feedback.Transport.pulled_cont
#print axioms Kasumi.Evolve.Feedback.Transport.pulled_change
#print axioms Kasumi.Evolve.Feedback.Transport.can_integrate
#print axioms Kasumi.Evolve.Feedback.Transport.density_cont
#print axioms Kasumi.Evolve.Feedback.Transport.exact_integral
#print axioms Kasumi.Evolve.Feedback.Transport.moment_balance
#print axioms Kasumi.Evolve.Feedback.Transport.pair_bound
#print axioms Kasumi.Evolve.Feedback.Transport.paired_integrable
#print axioms Kasumi.Evolve.Feedback.Transport.moment_estimate
#print axioms Kasumi.Evolve.Feedback.Transport.moment_error
#print axioms Kasumi.Evolve.Feedback.Equations.kinetic_c1
#print axioms Kasumi.Evolve.Feedback.Equations.kinetic_work
#print axioms Kasumi.Evolve.Feedback.Equations.balance_of_c1
#print axioms Kasumi.Evolve.Feedback.Equations.pressureless
#print axioms Kasumi.Evolve.Feedback.Equations.coupled_solution

#print axioms Kasumi.Evolve.Feedback.Equations.drift_bound
#print axioms Kasumi.Evolve.Feedback.Equations.energy_scalar
#print axioms Kasumi.Evolve.Feedback.Equations.kinetic_pair
#print axioms Kasumi.Evolve.Feedback.Equations.kinetic_error
