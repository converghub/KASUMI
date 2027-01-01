import continuum_positive
import continuum_system

/-!
The chamber initial-boundary problem. The wall is a time trace at fixed
spatial coordinates. Its compatibility is tested using the data alone.
-/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Evolve EvolveMotion Set
open scoped NNReal

variable {F : Law} {g w u : Profile} {p q : State}

def Wall (F : Law) (g w : Profile) :=
  ∀ x ∈ box, lateral x → w (line x 0) = g (line x 0) ∧
    Track (dynamics F x) 0 1 (fun t => w (line x t))

theorem reduced (d : Data F g) (hp : Prescribed F g w p) :
    Evolution F g (thermal p) :=
  ⟨thermal_c1 hp.1,thermal_rate hp.1 d.smooth.continuous,hp.2.1⟩

theorem required (d : Data F g) (hp : Prescribed F g w p) : Wall F g w := by
  intro x hx hl
  have h := reduced d hp
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w (line x t) = thermal p (line x t) :=
    (hp.2.2 _ (line_box hx ht) hl).symm
  refine ⟨(he 0 (left_mem_Icc.mpr zero_le_one)).trans
    (h.initial _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl),?_⟩
  intro t ht
  dsimp only
  rw [he t ht]
  exact (exact_path h.smooth h.rate hx t ht).congr_of_mem he ht

theorem sufficient (d : Data F g) (hw : Wall F g w) (h : Evolution F g u) :
    Prescribed F g w (install F u) := by
  refine ⟨install_chamber d.balanced h.smooth h.rate,h.initial,fun x hx hl => ?_⟩
  obtain ⟨hi,ht⟩ := hw x hx hl
  have e := path_agreement d.smooth hx (exact_path h.smooth h.rate hx) ht
    ((h.initial _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl).trans hi.symm)
    (show x 0 ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.1⟩)
  simpa only [line_self] using e

theorem wall_iff (d : Data F g) : (∃ p, Prescribed F g w p) ↔ Wall F g w := by
  refine ⟨fun ⟨_,hp⟩ => required d hp,fun hw => ?_⟩
  obtain ⟨_,hu⟩ := evolve d
  exact ⟨_,sufficient d hw hu⟩

/-- Equality is on all physical components at all points of the box.
Extensions of fields outside the experiment may differ. -/
theorem all_values (d : Data F g) (hp : Prescribed F g w p) (hq : Prescribed F g w q)
    {x : X} (hx : x ∈ box) (i : Axis) : values p x i = values q x i := by
  obtain ⟨R,hR⟩ := cap_exists d.initial
  obtain ⟨G,K,hG,hK,_,he⟩ := truncate_law d.smooth R
  have lift {z : State} (h : Prescribed F g w z) : Prescribed G g w z := by
    have hr := trapped d (reduced d h) hR
    refine ⟨{ h.1 with closure := ?_ },h.2⟩
    intro y hy
    rw [he y hy _ (hr y hy),h.1.closure y hy]
  exact chamber_unique (F := G) (K := K) ⟨hG.continuous,fun y _ => hK y⟩
    (lift hp) (lift hq) hx i

/-- The error guarantee is relative to any candidate in the same energy
range. The cap is on the initial sum, with no reference field as input. -/
theorem node_bound (d : Data F g) (hp : Prescribed F g w p)
    {v : Profile} {s : Samples} {δ R : ℝ} {K : ℝ≥0}
    (hc : ContDiff ℝ 1 v) (hs : Resolved s F v) (hr : Cap g R)
    (hv : InRange v R) (hk : RangeLip F K R)
    (hi : ∀ z ∈ box, z 0 = 0 → dist (g z) (v z) ≤ δ)
    {x : X} (hx : x ∈ box) :
    dist (thermal p x) (v x) ≤ gronwallBound δ K s.total (x 0) ∧
    dist (p.input () x) ((install F v).input () x) ≤ K * gronwallBound δ K s.total (x 0) := by
  have h := reduced d hp
  rw [hp.1.closure x hx]
  exact error_on_range h.smooth h.rate hc hk (trapped d h hr) hv (all_rows hs hc)
    (fun z hz ht => by rw [h.initial z hz ht]; exact hi z hz ht) hx


/-- A compact family of reconstructions can be tested even when the
physical law is only continuous and the full chamber is nonunique. -/
theorem representable {B : Type} [MetricSpace B] {S : Set B} {v : B → Profile}
    (hs : IsCompact S) (hb : Balanced F) (hf : Continuous (fun z : X × Vec => F z.1 z.2))
    (hc : ∀ x, ContDiff ℝ 1 (v x))
    (hu : ∀ z ∈ box, Continuous (fun x => v x z))
    (hd : ∀ z ∈ box, Continuous (fun x => derivative (v x) z))
    (hi : ∀ x ∈ S, ∀ z ∈ box, z 0 = 0 → v x z = g z)
    (hw : ∀ x ∈ S, ∀ z ∈ box, lateral z → v x z = w z) :
    (∃ x ∈ S, Prescribed F g w (install F (v x))) ↔ Feasible S (problem F v).residual := by
  have ha : Admissible S (problem F v) :=
    ⟨fun x _ => domain F v (hc x),fun x _ => visible F v hf (hc x)⟩
  have hr := compact_family hs (residual_continuous F v hb hf hc hu hd)
  rw [← exists_iff ha hr]
  refine ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,h.1.solved,rfl⟩,?_⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x,hx,install_chamber hb (hc x)
    ((residual_zero_iff F v hb (hc x)).mp ((rows_exact ha hx).mp h)),hi x hx,hw x hx⟩

/-- The full regular chamber result. The same solution is used in the
initial-boundary problem, the weak balances, and every sample estimate. -/
theorem complete (d : Data F g) (hw : Wall F g w) :
    ∃ u, Evolution F g u ∧ Prescribed F g w (install F u) ∧
      (problem F id).residual u = 0 ∧
      (∀ φ, Test box φ → WeakSystem (install F u) φ ∧
        ∀ a, (∑ i, (install F u).eight φ a i) =
          a.stopped + (install F u).outflow φ - (install F u).reversible φ) ∧
      (∀ x ∈ box, (∀ i, 0 < u x i) ∧ (∑ i, u x i) = ∑ i, g (line x 0) i) ∧
      (∀ p, Prescribed F g w p → ∀ x ∈ box, ∀ i, values p x i = values (install F u) x i) ∧
      ∀ (v : Profile) (s : Samples) (δ R : ℝ) (K : ℝ≥0),
        ContDiff ℝ 1 v → Resolved s F v → Cap g R → InRange v R → RangeLip F K R →
        (∀ z ∈ box, z 0 = 0 → dist (g z) (v z) ≤ δ) →
        ∀ x ∈ box, dist (u x) (v x) ≤ gronwallBound δ K s.total (x 0) ∧
          dist (F x (u x)) (F x (v x)) ≤ K * gronwallBound δ K s.total (x 0) := by
  obtain ⟨v,hv⟩ := evolve d
  have hp := sufficient d hw hv
  refine ⟨v,hv,hp,(residual_zero_iff F id d.balanced (x := v) hv.smooth).mpr hv.rate,
    fun φ ht => ⟨install_weak d.balanced hv.smooth hv.rate ht,
      eight_balance hp.1.solved ht (install_finite F v φ)⟩,
    fun _ hx => positive_total d hv hx,fun _ h _ hx => all_values d h hp hx,?_⟩
  exact fun _ _ _ _ _ hc hs hr ha hk hi _ hx => node_bound d hp hc hs hr ha hk hi hx

end Kasumi.Continuum.Chamber
end
#print axioms Kasumi.Continuum.Chamber.reduced
#print axioms Kasumi.Continuum.Chamber.required
#print axioms Kasumi.Continuum.Chamber.sufficient
#print axioms Kasumi.Continuum.Chamber.wall_iff
#print axioms Kasumi.Continuum.Chamber.all_values
#print axioms Kasumi.Continuum.Chamber.node_bound
#print axioms Kasumi.Continuum.Chamber.representable
#print axioms Kasumi.Continuum.Chamber.complete
