import ImpactGermTune

/-! Exact calibration on an arbitrary set of thermodynamic states.
The useful coordinates for the range problem are volume and measured
energy. Limits of calibration points matter even when entropy tends
to infinity along the calibrating sequence. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Filter Set
open scoped Topology

def ValuesOn (K : Set (ℝ × ℝ)) (u v : Caloric) :=
  ∀ p ∈ K, v.U p.1 p.2 = u.U p.1 p.2

def GermsOn (K : Set (ℝ × ℝ)) (u v : Caloric) :=
  ∀ p ∈ K, Agrees u v p.1 p.2

/-- A vertical interval containing both old and requested energies
fits into a probe-free open rectangle in the volume-energy plane. -/
def Gap (K : Set (ℝ × ℝ)) (u : Caloric) (δ a z : ℝ) :=
  ∃ R L H, 0 < R ∧ L < min (u.U δ a) z ∧ max (u.U δ a) z < H ∧
    ∀ p ∈ K, (p.1-δ)^2 ≤ R → u.U p.1 p.2 < L ∨ H < u.U p.1 p.2

variable {K : Set (ℝ × ℝ)} {u v : Caloric} {δ a α L H : ℝ}

theorem values_of_germs (h : GermsOn K u v) : ValuesOn K u v :=
  fun p hp => agrees_value (h p hp)

theorem state_continuous (hu : Smooth u) (hδ : 0 < δ) (a : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => u.U p.1 p.2) (δ,a) := by
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  exact ((ho.contDiffOn_iff.mp hu) (a := (δ,a)) hδ).continuousAt

theorem isentrope_continuous (hu : Smooth u) (hδ : 0 < δ) (a : ℝ) :
    ContinuousAt (fun τ => u.U τ a) δ :=
  (state_continuous hu hδ a).comp (f := fun τ => (τ,a))
    (continuousAt_id.prodMk continuousAt_const)

theorem known_limit (hu : Smooth u) (hv : Smooth v) (hδ : 0 < δ)
    (he : ValuesOn K u v) (hp : (δ,a) ∈ closure K) : v.U δ a = u.U δ a := by
  by_contra hn
  have hc := (state_continuous hv hδ a).sub (state_continuous hu hδ a)
  have hne := hc.eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨p,hp',h'⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually hne).exists
  exact h' (sub_eq_zero.mpr (he p hp'))

theorem missed_interval (hn : (δ,a) ∉ closure K) :
    ∃ l h, l < a ∧ a < h ∧
      ∀ᶠ τ in 𝓝 δ, ∀ s, (τ,s) ∈ K → s ≤ l ∨ h ≤ s := by
  obtain ⟨U,hU,V,hV,hUV⟩ :=
    mem_nhds_prod_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hn)
  obtain ⟨l,h,⟨hl,hh⟩,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨l,h,hl,hh,?_⟩
  filter_upwards [hU] with τ hτ
  intro s hs
  by_contra! hno
  exact hUV (show (τ,s) ∈ U ×ˢ V from ⟨hτ,h' hno⟩) (subset_closure hs)

theorem low_near (hu : Smooth u) (hv : Smooth v) (hδ : 0 < δ)
    (h : min (u.U δ α) (v.U δ α) < L) :
    ∀ᶠ τ in 𝓝 δ, min (u.U τ α) (v.U τ α) < L := by
  rcases min_lt_iff.mp h with h'|h'
  · filter_upwards [(isentrope_continuous hu hδ α).eventually_lt continuousAt_const h']
      with τ hτ
    exact (min_le_left _ _).trans_lt hτ
  filter_upwards [(isentrope_continuous hv hδ α).eventually_lt continuousAt_const h']
    with τ hτ
  exact (min_le_right _ _).trans_lt hτ

theorem high_near (hu : Smooth u) (hv : Smooth v) (hδ : 0 < δ)
    (h : H < max (u.U δ α) (v.U δ α)) :
    ∀ᶠ τ in 𝓝 δ, H < max (u.U τ α) (v.U τ α) := by
  rcases lt_max_iff.mp h with h'|h'
  · filter_upwards [continuousAt_const.eventually_lt (isentrope_continuous hu hδ α) h']
      with τ hτ
    exact hτ.trans_le (le_max_left _ _)
  filter_upwards [continuousAt_const.eventually_lt (isentrope_continuous hv hδ α) h']
    with τ hτ
  exact hτ.trans_le (le_max_right _ _)

theorem gap_required (hu : Smooth u) (hv : Smooth v) (hδ : 0 < δ)
    (he : ValuesOn K u v) (hn : (δ,a) ∉ closure K) : Gap K u δ a (v.U δ a) := by
  obtain ⟨l,h,hl,hh,ho⟩ := missed_interval hn
  obtain ⟨L,hL,hL'⟩ := exists_between (min_lt_min (u.increases δ hδ hl) (v.increases δ hδ hl))
  obtain ⟨H,hH,hH'⟩ := exists_between (max_lt_max (u.increases δ hδ hh) (v.increases δ hδ hh))
  have hpos : ∀ᶠ t in 𝓝 δ, 0 < t := lt_mem_nhds hδ
  have hs := hpos.and (ho.and ((low_near hu hv hδ hL).and (high_near hu hv hδ hH')))
  obtain ⟨ε,hε,hg⟩ := Metric.eventually_nhds_iff.mp hs
  have hp := sq_pos_of_pos hε
  refine ⟨ε^2/2,L,H,half_pos hp,hL',hH,?_⟩
  rintro ⟨τ,s⟩ hk hr
  have hd : dist τ δ < ε := by
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (hr.trans_lt (half_lt_self hp)) hε.le
  obtain ⟨hτ,ht,hlo,hhi⟩ := hg hd
  have hx : v.U τ s = u.U τ s := he (τ,s) hk
  rcases ht s hk with hsl|hsh
  · left
    exact lt_of_le_of_lt (le_min ((u.increases τ hτ).monotone hsl)
      (hx.symm.trans_le ((v.increases τ hτ).monotone hsl))) hlo
  right
  exact hhi.trans_le (max_le ((u.increases τ hτ).monotone hsh)
    (((v.increases τ hτ).monotone hsh).trans_eq hx))

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.values_of_germs
#print axioms Kasumi.Impact.Interface.Germ.state_continuous
#print axioms Kasumi.Impact.Interface.Germ.isentrope_continuous
#print axioms Kasumi.Impact.Interface.Germ.known_limit
#print axioms Kasumi.Impact.Interface.Germ.missed_interval
#print axioms Kasumi.Impact.Interface.Germ.low_near
#print axioms Kasumi.Impact.Interface.Germ.high_near
#print axioms Kasumi.Impact.Interface.Germ.gap_required
