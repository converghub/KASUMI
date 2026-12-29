import ImpactGermLocal

/-! The new law depends only on the old law, the two thermodynamic
states and the requested specific energy gain. No geometry or velocity
is used. Only continuity in entropy at the final state is needed. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Filter Set
open scoped Topology

variable {u v : Caloric} {τ δ a b g z L R : ℝ}

theorem local_target (hδ : 0 < δ) (hs : a < b) (hc : ContinuousAt (u.U δ) b)
    (hR : 0 < R) (hx : L < u.U δ a) (hl : L < z) (hz : z < u.U δ b) :
    ∃ β H v, β < b ∧ Localized u v δ R β L H ∧ v.U δ a = z := by
  obtain ⟨H,hlo,hhi⟩ := exists_between (max_lt (u.increases δ hδ hs) hz)
  have ht : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  have he : ∀ᶠ t in 𝓝 b, H < u.U δ t := continuousAt_const.eventually_lt hc hhi
  obtain ⟨β,hβ,hH⟩ := (ht.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv⟩ := localize hR hH hx hl (max_lt_iff.mp hlo).1 (max_lt_iff.mp hlo).2
  exact ⟨β,H,v,hβ,hv⟩

structure Tuned (u v : Caloric) (τ δ a b g : ℝ) extends Preserves u v where
  upstream : ∀ s, Agrees u v τ s
  downstream : Agrees u v δ b
  target : v.U δ a = u.U δ b - g

def Floor (L : ℝ) (u : Caloric) := ∀ τ s, 0 < τ → L < u.U τ s

theorem tuned_floor (hδ : 0 < δ) (hv : τ ≠ δ) (hs : a < b)
    (hc : ContinuousAt (u.U δ) b) (hg : 0 < g)
    (hx : L < u.U δ a) (hl : L < u.U δ b - g) :
    ∃ v, Tuned u v τ δ a b g ∧ (Floor L u → Floor L v) := by
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hv)
  obtain ⟨β,H,v,hβ,hm,he⟩ := local_target hδ hs hc (half_pos hp) hx hl (sub_lt_self _ hg)
  exact ⟨v,⟨hm.toPreserves,off_germ hm (half_lt_self hp),above_germ hm hδ hβ,he⟩,
    fun hu t s ht => hm.floor t s (hu t s ht)⟩

theorem tunable (hδ : 0 < δ) (hv : τ ≠ δ) (hs : a < b)
    (hc : ContinuousAt (u.U δ) b) (hg : 0 < g) : ∃ v, Tuned u v τ δ a b g := by
  obtain ⟨L,hl⟩ := exists_lt (min (u.U δ a) (u.U δ b-g))
  obtain ⟨v,hv',_⟩ := tuned_floor hδ hv hs hc hg (lt_min_iff.mp hl).1 (lt_min_iff.mp hl).2
  exact ⟨v,hv'⟩

/-- One choice for each pair of states and gain. Outside the feasible
parameters the fallback makes this a total map into caloric laws. -/
def tune (u : Caloric) (τ δ a b g : ℝ) : Caloric := by
  classical
  exact if h : ∃ v, Tuned u v τ δ a b g then Classical.choose h else u

theorem tune_spec (hδ : 0 < δ) (hv : τ ≠ δ) (hs : a < b)
    (hc : ContinuousAt (u.U δ) b) (hg : 0 < g) :
    Tuned u (tune u τ δ a b g) τ δ a b g := by
  have h := tunable hδ hv hs hc hg
  rw [tune,dif_pos h]
  exact Classical.choose_spec h

theorem agrees_value (h : Agrees u v τ a) : v.U τ a = u.U τ a :=
  by unfold Agrees at h; exact h.eq_of_nhds

theorem tuned_gain (h : Tuned u v τ δ a b g) : v.U δ b - v.U δ a = g := by
  rw [agrees_value h.downstream,h.target,sub_sub_cancel]

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.local_target
#print axioms Kasumi.Impact.Interface.Germ.tuned_floor
#print axioms Kasumi.Impact.Interface.Germ.tunable
#print axioms Kasumi.Impact.Interface.Germ.tune_spec
#print axioms Kasumi.Impact.Interface.Germ.agrees_value
#print axioms Kasumi.Impact.Interface.Germ.tuned_gain
