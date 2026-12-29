import ThermalData
import Mathlib.Analysis.Convex.Cone.Extension

/-!
Sharp dual certificates for finite linear readings with closed error bars.
Use the product of a total variation ball and a unit box, keeping the error
variables even at sensors with zero tolerance. Extension from the kernel of
the measurement equations gives the certificate without dividing by a
tolerance, a rank condition, or a strict feasibility hypothesis.
-/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine

variable {I D : Type*} [Fintype I]

/-- Fill both signed parts with the same point mass to obtain probabilities. -/
theorem padded_pair [Nonempty I] (w : I → ℝ) (s : ℝ)
    (hz : ∑ i, w i = 0) (hs : 0 < s) (hw : ∑ i, |w i| ≤ s) :
    ∃ p q, Prob p ∧ Prob q ∧ ∀ f : I → ℝ, dot p f - dot q f = 2 * dot w f / s := by
  classical
  let i₀ := Classical.arbitrary I
  let u := fun i => |w i| + if i₀ = i then s - ∑ k, |w k| else 0
  have hu : ∑ i, u i = s := by simp [u, sum_add_distrib]
  have lower (i : I) : |w i| ≤ u i := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr hw
    · exact le_rfl
  refine ⟨fun i => (u i + w i) / s, fun i => (u i - w i) / s, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · exact fun i => div_nonneg (by linarith [lower i, neg_le_abs (w i)]) hs.le
  · simp only [div_eq_mul_inv, ←sum_mul, sum_add_distrib, hu, hz, add_zero, mul_inv_cancel₀ hs.ne']
  · exact fun i => div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (lower i))) hs.le
  · simp only [div_eq_mul_inv, ←sum_mul, sum_sub_distrib, hu, hz, sub_zero, mul_inv_cancel₀ hs.ne']
  · intro f
    unfold dot
    rw [←sum_sub_distrib, mul_sum, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by ring

theorem contrast_bound [Nonempty I] {A : D → I → ℝ} {ε : D → ℝ} {f : I → ℝ} {r : ℝ}
    (h : PairBound A ε f r) (w : I → ℝ) (s : ℝ)
    (hz : ∑ i, w i = 0) (hw : ∑ i, |w i| ≤ s)
    (hm : ∀ j, |see A w j| ≤ s * ε j) : dot w f ≤ r * s := by
  have h0 : 0 ≤ s := (sum_nonneg fun i _ => abs_nonneg (w i)).trans hw
  rcases h0.eq_or_lt with h0 | h0
  · have he (i : I) : w i = 0 := abs_nonpos_iff.mp
      ((single_le_sum (f := fun i => |w i|) (fun j _ => abs_nonneg _) (mem_univ i)).trans
        (hw.trans_eq h0.symm))
    simp [dot, he, ←h0]
  obtain ⟨p,q,hp,hq,hd⟩ := padded_pair w s hz h0 hw
  have close (j : D) : |see A p j - see A q j| ≤ 2 * ε j := by
    unfold see
    rw [hd, abs_div, abs_mul, abs_of_pos h0, abs_of_pos (by norm_num : (0:ℝ) < 2),
        div_le_iff₀ h0]
    calc
      _ ≤ 2 * (s * ε j) := mul_le_mul_of_nonneg_left (hm j) (by norm_num)
      _ = _ := by ring
  have hs := (le_abs_self _).trans (h p q hp hq close)
  rw [hd, div_le_iff₀ h0] at hs
  linarith

/-- Constraint operator for a zero-mass contrast and scaled sensor noise. -/
def constraints (A : D → I → ℝ) (ε : D → ℝ) :
    ((I → ℝ) × (D → ℝ)) →ₗ[ℝ] ℝ × (D → ℝ) where
  toFun x := (∑ i, x.1 i, fun j => see A x.1 j - ε j * x.2 j)
  map_add' x y := by
    ext <;> simp [see, dot, mul_add, add_mul, sum_add_distrib]
    ring
  map_smul' c x := by
    ext <;> simp [see, dot, mul_sub, mul_sum, mul_assoc, mul_left_comm]

variable [Fintype D]

def box_size (x : (I → ℝ) × (D → ℝ)) : ℝ := max (∑ i, |x.1 i|) ‖x.2‖

theorem box_size_smul (c : ℝ) (hc : 0 < c) (x : (I → ℝ) × (D → ℝ)) :
    box_size (c • x) = c * box_size x := by
  simp [box_size, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc, ←mul_sum,
    mul_max_of_nonneg _ _ hc.le]

theorem box_size_add (x y : (I → ℝ) × (D → ℝ)) :
    box_size (x+y) ≤ box_size x + box_size y := by
  unfold box_size
  refine max_le ?_ ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

/-- The extension agrees with the target on compatible contrasts and is
bounded by the proposed radius on the product unit ball. -/
theorem extend_contrasts [Nonempty I] {A : D → I → ℝ} {ε : D → ℝ} {f : I → ℝ} {r : ℝ}
    (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) (h : PairBound A ε f r) :
    ∃ g : ((I → ℝ) × (D → ℝ)) →ₗ[ℝ] ℝ,
      (∀ x, constraints A ε x = 0 → g x = dot x.1 f) ∧
      ∀ x, box_size x ≤ 1 → |g x| ≤ r := by
  let F := (pairing f).comp (LinearMap.fst ℝ (I → ℝ) (D → ℝ))
  let S := LinearMap.ker (constraints A ε)
  have bound (x : S) : F x ≤ r * box_size (x : (I → ℝ) × (D → ℝ)) := by
    have hx : constraints A ε x.val = 0 := x.property
    refine contrast_bound h x.val.1 _ (congrArg Prod.fst hx) (le_max_left _ _) ?_
    intro j
    have hm : see A x.val.1 j - ε j * x.val.2 j = 0 :=
      congrFun (congrArg Prod.snd hx) j
    rw [sub_eq_zero.mp hm, abs_mul, abs_of_nonneg (he j), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (he j)
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm x.val.2 j).trans (le_max_right _ _)
  obtain ⟨g,hg,hb⟩ := exists_extension_of_le_sublinear (F.toPMap S)
    (fun x => r * box_size x)
    (fun c hc x => by simp only [box_size_smul c hc, mul_left_comm r c])
    (fun x y => by
      simp only [←mul_add]
      exact mul_le_mul_of_nonneg_left (box_size_add x y) hr) bound
  refine ⟨g,fun x hx => hg ⟨x,hx⟩,fun x hx => abs_le.mpr ⟨?_,?_⟩⟩
  · have hn := hb (-x)
    have hneg : box_size (-x) = box_size x := by simp [box_size]
    rw [map_neg, hneg] at hn
    linarith [mul_le_of_le_one_right hr hx]
  · exact (hb x).trans (mul_le_of_le_one_right hr hx)

/-- Read the residual at a unit mass. Both noise signs are tested so the
box cost is added to the absolute residual. -/
theorem extract_dual {A : D → I → ℝ} {ε : D → ℝ} {f : I → ℝ} {r : ℝ}
    (g : ((I → ℝ) × (D → ℝ)) →ₗ[ℝ] ℝ)
    (hg : ∀ x, constraints A ε x = 0 → g x = dot x.1 f)
    (hb : ∀ x, box_size x ≤ 1 → |g x| ≤ r) : Dual A ε f r := by
  classical
  let F := (pairing f).comp (LinearMap.fst ℝ (I → ℝ) (D → ℝ))
  obtain ⟨L,hL⟩ := factor (constraints A ε) (F-g)
    (fun x hx => sub_eq_zero.mpr (hg x hx).symm)
  obtain ⟨a,b,hab⟩ := coordinates L
  refine ⟨a,b,fun i => ?_⟩
  let e := fun k => if i = k then (1:ℝ) else 0
  have unit (y : D → ℝ) (hy : ‖y‖ ≤ 1) :
      |f i - (a + ∑ j, b j * A j i) + ∑ j, b j * (ε j * y j)| ≤ r := by
    have hunit : box_size (e, y) ≤ 1 := max_le (by simp [e, apply_ite abs]) hy
    have hf : F (e,y) = f i := by simp [F, pairing, e, dot]
    have hc : constraints A ε (e,y) = (1,fun j => A j i - ε j * y j) := by
      ext <;> simp [constraints, see, dot, e]
    have hid := hL (e,y)
    rw [LinearMap.sub_apply, hf, hc, hab] at hid
    simp only [dot, mul_sub, sum_sub_distrib] at hid
    rw [show f i - (a + ∑ j, b j * A j i) + ∑ j, b j * (ε j * y j) = g (e,y)
          by linarith]
    exact hb _ hunit
  let s := fun j => if 0 ≤ b j then (1:ℝ) else -1
  have hs : ‖s‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold s
    split <;> simp
  have hs' : ∑ j, b j * (ε j * s j) = ∑ j, |b j| * ε j := by
    refine sum_congr rfl fun j _ => ?_
    unfold s
    split
    · rename_i h
      simp [abs_of_nonneg h]
    · rename_i h
      simp [abs_of_neg (lt_of_not_ge h)]
  have hu := (abs_le.mp (unit s hs)).2
  have hl := (abs_le.mp (unit (-s) (by simpa using hs))).1
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hs'] at hl
  rw [hs'] at hu
  apply le_sub_iff_add_le.mp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem from_affine {A : D → I → ℝ} {ε : D → ℝ} {f : I → ℝ} {r : ℝ}
    {a : ℝ} {b : D → ℝ}
    (hab : ∀ i, |f i - (a + ∑ j, b j * A j i)| + (∑ j, |b j| * ε j) ≤ r)
    {p : I → ℝ} {y : D → ℝ} (hy : Fit A ε y p) : |dot p f - (a + dot b y)| ≤ r := by
  let C := ∑ j, |b j| * ε j
  have bias (p : I → ℝ) (hp : Prob p) : |dot p f - (a + dot b (see A p))| ≤ r-C := by
    have hA : ∑ i, p i * (∑ j, b j * A j i) = dot b (see A p) := by
      simp only [dot, see, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    calc
      _ = |∑ i, p i * (f i - (a + ∑ j, b j * A j i))| := by
        simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hA, ←sum_mul, hp.2, one_mul]
        rfl
      _ ≤ ∑ i, |p i * (f i - (a + ∑ j, b j * A j i))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i * (r-C) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hp.1 i)]
        exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (hab i)) (hp.1 i)
      _ = _ := by rw [←sum_mul, hp.2, one_mul]
  have hn : |dot b (see A p) - dot b y| ≤ C := by
    unfold dot C
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [←mul_sub,abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hy.2 j) (abs_nonneg _)
  obtain ⟨p₁,p₂⟩ := abs_le.mp (bias p hy.1)
  obtain ⟨n₁,n₂⟩ := abs_le.mp hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def middle (x y : D → ℝ) (j : D) := (x j + y j)/2

omit [Fintype D] in
theorem overlap {A : D → I → ℝ} {ε : D → ℝ} {p q : I → ℝ}
    (hp : Prob p) (hq : Prob q) (hm : ∀ j, |see A p j - see A q j| ≤ 2*ε j) :
    Fit A ε (middle (see A p) (see A q)) p ∧ Fit A ε (middle (see A p) (see A q)) q := by
  refine ⟨⟨hp,fun j => ?_⟩,⟨hq,fun j => ?_⟩⟩ <;>
    obtain ⟨hl,hr⟩ := abs_le.mp (hm j) <;>
    unfold middle <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem two_points {x y z r : ℝ} (h : |x-z| ≤ r) (h' : |y-z| ≤ r) : |x-y| ≤ 2*r := by
  obtain ⟨u,v⟩ := abs_le.mp h
  obtain ⟨w,d⟩ := abs_le.mp h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem certificate_bound {A : D → I → ℝ} {ε : D → ℝ} {f : I → ℝ} {r : ℝ}
    (h : Dual A ε f r) : PairBound A ε f r := by
  obtain ⟨a,b,hab⟩ := h
  intro p q hp hq hm
  obtain ⟨u,v⟩ := overlap hp hq hm
  exact two_points (from_affine hab u) (from_affine hab v)

/-- Complete characterization of the pairwise worst-case radius by one affine
certificate, valid also for redundant observations and zero error bars. -/
theorem duality [Nonempty I] (A : D → I → ℝ) (ε : D → ℝ) (f : I → ℝ) (r : ℝ)
    (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) : PairBound A ε f r ↔ Dual A ε f r := by
  refine ⟨fun h => ?_, certificate_bound⟩
  obtain ⟨g,hg,hb⟩ := extend_contrasts he hr h
  exact extract_dual g hg hb

end Kasumi.Thermal
#print axioms Kasumi.Thermal.padded_pair
#print axioms Kasumi.Thermal.contrast_bound
#print axioms Kasumi.Thermal.box_size_smul
#print axioms Kasumi.Thermal.box_size_add
#print axioms Kasumi.Thermal.extend_contrasts
#print axioms Kasumi.Thermal.extract_dual
#print axioms Kasumi.Thermal.from_affine
#print axioms Kasumi.Thermal.overlap
#print axioms Kasumi.Thermal.two_points
#print axioms Kasumi.Thermal.certificate_bound
#print axioms Kasumi.Thermal.duality
