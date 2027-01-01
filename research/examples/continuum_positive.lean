import continuum_extension
import continuum_invariant
import continuum_cutoff
import continuum_nodes

/-! Existence without a smallness restriction or a global growth bound on
the exchange law. Positivity and conservation trap each trajectory before
the auxiliary cutoff can affect the equations. -/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Evolve EvolveMotion Set Metric
open scoped NNReal

variable {F G : Law} {u g w : Profile} {R : ℝ}

/-- Only data, not a solution or a flow map, occur here. -/
structure Data (F : Law) (g : Profile) : Prop where
  smooth : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2)
  balanced : Balanced F
  inward : Inward F
  initial : ContDiff ℝ 1 g
  positive : ∀ x ∈ box, x 0 = 0 → ∀ i, 0 < g x i

def Cap (g : Profile) (R : ℝ) :=
  ∀ x ∈ box, x 0 = 0 → (∑ i, g x i) ≤ R

theorem cap_exists (hg : ContDiff ℝ 1 g) : ∃ R, Cap g R := by
  have ht : Continuous (fun x => ∑ i, g x i) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).comp hg.continuous
  obtain ⟨r,hr⟩ := compact_box.bddAbove_image ht.continuousOn
  exact ⟨r,fun x hx _ => hr ⟨x,hx,rfl⟩⟩

theorem scaled_data (d : Data F g)
    (hc : ContDiff ℝ 1 (fun z : X × Vec => G z.1 z.2))
    (hs : ∀ x v, ∃ a : ℝ, 0 ≤ a ∧ G x v = a • F x v) :
    Data G g := by
  refine ⟨hc,?_,?_,d.initial,d.positive⟩
  · intro x hx v
    obtain ⟨a,_,e⟩ := hs x v
    simp only [e,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,d.balanced x hx v,mul_zero]
  · intro x hx v hv i hi
    obtain ⟨a,ha,e⟩ := hs x v
    rw [e]
    exact mul_nonneg ha (d.inward x hx v hv i hi)

structure Evolution (F : Law) (g u : Profile) : Prop where
  smooth : ContDiff ℝ 1 u
  rate : ExactRate F u
  initial : ∀ x ∈ box, x 0 = 0 → u x = g x

theorem positive_total (d : Data F g) (h : Evolution F g u) {x : X} (hx : x ∈ box) :
    (∀ i, 0 < u x i) ∧ (∑ i, u x i) = ∑ i, g (line x 0) i := by
  have hi (z : X) (hz : z ∈ box) (ht : z 0 = 0) : ∀ i, 0 < u z i := by
    rw [h.initial z hz ht]
    exact d.positive z hz ht
  have hq := invariant d.smooth d.balanced d.inward h.smooth h.rate hi hx
  rw [h.initial _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl] at hq
  exact hq

theorem trapped (d : Data F g) (h : Evolution F g u) (hr : Cap g R) : InRange u R := by
  intro x hx
  obtain ⟨hp,hs⟩ := positive_total d h hx
  have hsum := hs.trans_le (hr _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl)
  have bound (i : Axis) : u x i ≤ R :=
    (Finset.single_le_sum (f := u x) (fun j _ => (hp j).le) (Finset.mem_univ i)).trans hsum
  apply (pi_norm_le_iff_of_nonneg ((hp 0).le.trans (bound 0))).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (hp i)]
  exact bound i

/-- The cut-off disappears on the entire box, including its boundary. -/
theorem evolve (d : Data F g) : ∃ u, Evolution F g u := by
  obtain ⟨r,hr⟩ := cap_exists d.initial
  obtain ⟨G,K,hG,hK,hs,he⟩ := truncate_law d.smooth r
  obtain ⟨v,hv,hf,hi⟩ := smooth_profile hG hK d.initial
  have hb := trapped (scaled_data d hG hs) ⟨hv,hf,hi⟩ hr
  refine ⟨v,hv,fun x hx i => ?_,hi⟩
  rw [hf x hx,he x hx _ (hb x hx)]

theorem range_lipschitz (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2)) (R : ℝ) :
    ∃ K, RangeLip F K R := by
  obtain ⟨G,K,_,hK,_,he⟩ := truncate_law hf R
  refine ⟨K,fun x hx => LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_⟩
  rw [← he x hx v (by simpa using hv),← he x hx w (by simpa using hw)]
  exact (hK x).dist_le_mul _ _

/-- Uniqueness of two paths requires only a bound on their combined
compact images. This applies even to an incompatible wall proposal. -/
theorem path_agreement (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2))
    {x : X} (hx : x ∈ box) {a b : ℝ → Vec}
    (ha : Track (dynamics F x) 0 1 a) (hb : Track (dynamics F x) 0 1 b)
    (h₀ : a 0 = b 0) : EqOn a b (Icc 0 1) := by
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (exact_track ha).cont
  obtain ⟨s,hs⟩ := isCompact_Icc.exists_bound_of_continuousOn (exact_track hb).cont
  obtain ⟨G,K,_,hK,_,he⟩ := truncate_law hf (max r s)
  have same {v : ℝ → Vec} (h : Track (dynamics F x) 0 1 v)
      (hR : ∀ t ∈ Icc (0:ℝ) 1, ‖v t‖ ≤ max r s) : Track (dynamics G x) 0 1 v := by
    intro t ht
    rw [dynamics,he _ (line_box hx ht) _ (hR t ht)]
    exact h t ht
  exact EvolveMotion.unique (K := K) (fun _ _ => hK _)
    (same ha fun t ht => (hr t ht).trans (le_max_left _ _))
    (same hb fun t ht => (hs t ht).trans (le_max_right _ _)) h₀

theorem agree (d : Data F g) (h : Evolution F g u) (k : Evolution F g w) :
    EqOn u w box := by
  intro x hx
  have h₀ : u (line x 0) = w (line x 0) := by
    have hz := line_box hx (left_mem_Icc.mpr zero_le_one)
    rw [h.initial _ hz rfl,k.initial _ hz rfl]
  simpa only [line_self] using path_agreement d.smooth hx
    (exact_path h.smooth h.rate hx) (exact_path k.smooth k.rate hx) h₀
    (show x 0 ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.1⟩)

end Kasumi.Continuum.Chamber
end
#print axioms Kasumi.Continuum.Chamber.cap_exists
#print axioms Kasumi.Continuum.Chamber.scaled_data
#print axioms Kasumi.Continuum.Chamber.positive_total
#print axioms Kasumi.Continuum.Chamber.trapped
#print axioms Kasumi.Continuum.Chamber.evolve
#print axioms Kasumi.Continuum.Chamber.range_lipschitz
#print axioms Kasumi.Continuum.Chamber.path_agreement
#print axioms Kasumi.Continuum.Chamber.agree
