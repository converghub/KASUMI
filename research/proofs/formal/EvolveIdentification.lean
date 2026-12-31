import EvolveBlind
import EvolveThermalReduce

/-! The exact space-time criterion for perfect measurements.
A late gas reading controls the entire history at its location. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

variable {S : Set X} {p q : State} {x : X}

theorem profile (hp : Problem p) (hx : x ∈ box) :
    ∃ a ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      gas p (line x t) = 1 + beta x * start (t-a) := by
  have hd := history_at (increment_c1 p hp.toMedium) (increment_equation p hp.toMedium) hx
  have hz := increment_zero p hp (line x 0) (line_box hx (left_mem_Icc.mpr zero_le_one))
    (.inl rfl)
  obtain ⟨a,ha,he⟩ := classify (beta_bounds hx).1 zero_le_one hd hz
  refine ⟨a,ha,fun t ht => ?_⟩
  have h : gas p (line x t) - 1 = _ := he t ht
  linarith only [h]

theorem range_gas (hp : Problem p) (hx : x ∈ box) :
    gas p x - 1 ∈ Icc 0 (beta x * (x 0)^2) := by
  obtain ⟨a,ha,he⟩ := profile hp hx
  have e := he (x 0) ⟨hx.1,hx.2.1⟩
  rw [line_self] at e
  obtain ⟨hl,hu⟩ := start_range ha.1 hx.1
  have hb := (beta_bounds hx).1
  rw [e, add_sub_cancel_left]
  exact ⟨mul_nonneg hb hl,mul_le_mul_of_nonneg_left hu hb⟩

/-- The same branch that is larger now was already strictly larger
at every time after its onset and remains so until the end. -/
theorem separated (hp : Problem p) (hq : Problem q) (hx : x ∈ box)
    (hlt : gas q x < gas p x) :
    ∃ a ∈ Ico 0 (x 0), gas p x = 1 + beta x * (x 0 - a)^2 ∧
      ∀ s ∈ Ioc a 1, gas q (line x s) < gas p (line x s) := by
  obtain ⟨a,ha,ea⟩ := profile hp hx
  obtain ⟨b,_,eb⟩ := profile hq hx
  have ep := ea (x 0) ⟨hx.1,hx.2.1⟩
  have eq := eb (x 0) ⟨hx.1,hx.2.1⟩
  rw [line_self] at ep eq
  have hb := (beta_bounds hx).1
  have pos : 0 < beta x := by
    by_contra! hn
    rw [le_antisymm hn hb,zero_mul] at ep eq
    exact (ne_of_lt hlt) (eq.trans ep.symm)
  have hax : a < x 0 := by
    by_contra! hn
    simp [start, max_eq_right (sub_nonpos.mpr hn)] at ep
    linarith only [hlt, ep, (range_gas hq hx).1]
  have hab : a < b := by
    by_contra! hn
    have m := pow_le_pow_left₀ (le_max_right (x 0 - a) 0)
      (max_le_max (sub_le_sub_left hn (x 0)) (le_refl 0)) 2
    exact (not_le_of_gt hlt) (ep.trans_le ((add_le_add (le_refl (1:ℝ))
      (mul_le_mul_of_nonneg_left m hb)).trans_eq eq.symm))
  refine ⟨a,⟨ha.1,hax⟩,by simpa [start,max_eq_left (sub_nonneg.mpr hax.le)] using ep,?_⟩
  intro s hs
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hs.1.le,hs.2⟩
  rw [ea s ht,eb s ht]
  have less : max (s-b) 0 < s-a :=
    max_lt (sub_lt_sub_left hab s) (sub_pos.mpr hs.1)
  unfold start
  rw [max_eq_left (sub_nonneg.mpr hs.1.le)]
  gcongr

theorem determined (hS : S ⊆ box) (hp : Problem p) (hq : Problem q)
    (same : agree S p q) : EqOn (gas p) (gas q) (closure (past S)) := by
  have h1 {u v : State} (hu : Problem u) (hv : Problem v) (e : agree S u v)
      (z : X) (hz : z ∈ past S) : gas u z ≤ gas v z := by
    by_contra! hn
    obtain ⟨a,ha,_,hd⟩ := separated hu hv hz.1 hn
    rcases hz.2 with h|⟨t,ht,hm⟩
    · linarith only [ha.1,ha.2,h]
    · exact (ne_of_lt (hd t ⟨ha.2.trans_le ht,(hS hm).2.1⟩)) (e hm).symm
  exact closure_minimal
    (fun z hz => (h1 hp hq same z hz).antisymm (h1 hq hp (EqOn.symm same) z hz))
    (isClosed_eq (state_energy_c1 p hp.toMedium 0).continuous (state_energy_c1 q hq.toMedium 0).continuous)

def DelayBound (S : Set X) (x : X) (d : ℝ) :=
  ∀ s ∈ Icc 0 (x 0), line x s ∉ closure (past S) → beta x * (x 0 - s)^2 ≤ d

theorem diameter {d : ℝ} (hS : S ⊆ box) (hx : x ∈ box) (hd : 0 ≤ d) :
    (∀ u v, Problem u → Problem v → agree S u v → gas u x - gas v x ≤ d) ↔
      DelayBound S x d := by
  constructor
  · intro h s hs hole
    obtain ⟨u,v,hu,hv,he,eq⟩ := hidden hS hx hs hole
    exact eq.symm.trans_le (h u v hu hv he)
  · intro h u v hu hv he
    rcases le_or_gt (gas u x) (gas v x) with hle|hlt
    · exact (sub_nonpos.mpr hle).trans hd
    obtain ⟨a,ha,eq,hsep⟩ := separated hu hv hx hlt
    have hc : closure (Ioc a (x 0)) ⊆ {s | beta x * (x 0 - s)^2 ≤ d} := by
      refine closure_minimal ?_ (isClosed_le
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)) continuous_const)
      intro s hs
      exact h s ⟨ha.1.trans hs.1.le,hs.2⟩ fun hm =>
        (ne_of_lt (hsep s ⟨hs.1,hs.2.trans hx.2.1⟩)) (determined hS hu hv he hm).symm
    rw [closure_Ioc ha.2.ne] at hc
    have top : beta x * (x 0 - a)^2 ≤ d := hc (left_mem_Icc.mpr ha.2.le)
    linarith only [top, eq, (range_gas hv hx).1]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.profile
#print axioms Kasumi.Evolve.range_gas
#print axioms Kasumi.Evolve.separated
#print axioms Kasumi.Evolve.determined
#print axioms Kasumi.Evolve.diameter
