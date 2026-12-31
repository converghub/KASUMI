import EvolveBlind
import EvolveThermalReduce

/-! Vary the initial partition while keeping all mechanical fields
and the power law fixed. Uniqueness compares attained values in the
physical box, never arbitrary extensions of the fields outside it. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal Metric

structure Seeded (u : Scalar) (p : State) : Prop extends Medium p where
  data : ∀ x ∈ box, x 0 = 0 ∨ lateral x → ∀ i,
    (p.field () i).e x = base i + direction i * (beta x * (u x)^2)

def identified (u : Scalar) := {x : X | x ∈ box ∧ (beta x = 0 ∨ 0 < u x)}
def seedDense (u : Scalar) := box ⊆ closure (identified u)

def forecast (u : Scalar) (x : X) := beta x * (x 0 + u x)^2

def equalFields (p q : State) :=
  ∀ x ∈ box, ∀ i, values p x i = values q x i

variable {p q : State} {u a : Scalar} {x : X}

theorem seed_lift (h : SpatialTime a)
    (ini : ∀ x ∈ box, start (-a x) = (u x)^2) : Seeded u (lift (deposit a)) where
  toMedium := lift_medium _ (deposit_c1 h) (deposit_rate h)
  data y hy hz i := by
    rcases hz with he|he
    · simp [lift, liftField, deposit, he, ini y hy]
    · simp [lift, liftField, deposit, beta_lateral he]

def firstBranch (u : Scalar) := lift (deposit (-u))

theorem started (h : Schedule u) : Seeded u (firstBranch u) := by
  apply seed_lift
  · exact ⟨h.smooth.neg,fun y t => congrArg Neg.neg (h.spatial y t)⟩
  · intro y hy
    simp [start,max_eq_left (h.nonneg y hy)]

theorem initial_value (hp : Seeded u p) (hx : x ∈ box) (ht : x 0 = 0) :
    increment p x = beta x * (u x)^2 := by
  simp [increment,hp.data x hx (.inl ht),base,direction]

theorem seeded_form (hp : Seeded u p) (hx : x ∈ box) (i : Axis) :
    (p.field () i).e x = base i + direction i * increment p x := by
  apply energy_from_initial p hp.toMedium _ x hx i
  intro y hy hz j
  rw [initial_value hp hy hz, hp.data y hy (.inl hz)]

theorem forced (h : Schedule u) (hp : Seeded u p) (hx : x ∈ identified u) :
    increment p x = forecast u x := by
  have hx' := hx.1
  have hβ := (beta_bounds hx').1
  have hd := history_at (increment_c1 p hp.toMedium) (increment_equation p hp.toMedium) hx'
  have h0 := initial_value hp (line_box hx' (left_mem_Icc.mpr zero_le_one)) rfl
  rw [beta_line,h.spatial] at h0
  have ht : x 0 ∈ Icc (0:ℝ) 1 := ⟨hx'.1,hx'.2.1⟩
  rcases eq_or_lt_of_le hβ with hz|hpos
  · rw [← hz, zero_mul] at h0
    obtain ⟨a,_,he⟩ := classify hβ zero_le_one hd h0
    have he' := he (x 0) ht
    rw [line_self] at he'
    simp [he',forecast,← hz]
  have hu := hx.2.resolve_left hpos.ne'
  have hi : 0 < increment p (line x 0) := h0.symm ▸ mul_pos hpos (sq_pos_of_pos hu)
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < increment p (line x s) :=
    hi.trans_le (increasing hd (left_mem_Icc.mpr zero_le_one) hs hs.1)
  have e := active hβ hd le_rfl ht.1 ht.2
    (fun s hs => hl s ⟨hs.1.le,hs.2.le.trans ht.2⟩)
  rw [h0,Real.sqrt_mul hβ,Real.sqrt_sq hu.le,sub_zero] at e
  have hv := congrArg (fun v : ℝ => v^2) e
  simp only [Real.sq_sqrt (hl _ ht).le] at hv
  rw [line_self] at hv
  rw [hv,forecast,← mul_add,mul_pow,Real.sq_sqrt hβ,add_comm]

theorem determined_seed (h : Schedule u) (hc : seedDense u) (hp : Seeded u p) :
    EqOn (increment p) (forecast u) box := by
  have hf : Continuous (forecast u) :=
    beta_c1.continuous.mul (((continuous_apply 0).add h.smooth.continuous).pow 2)
  exact fun _ hx => closure_minimal (t := {z | increment p z = forecast u z})
    (fun _ hz => forced h hp hz)
    (isClosed_eq (increment_c1 p hp.toMedium).continuous hf) (hc hx)

theorem same_fields (hp : Seeded u p) (hq : Seeded u q) (hx : x ∈ box)
    (he : increment p x = increment q x) (i : Axis) : values p x i = values q x i := by
  obtain ⟨pρ,pv,pp,pq,pF,pW,pτ⟩ := hp.mechanical i
  obtain ⟨qρ,qv,qp,qq,qF,qW,qτ⟩ := hq.mechanical i
  simp only [values,pρ,pv,pp,pq,pF,pW,pτ,qρ,qv,qp,qq,qF,qW,qτ,hp.phases,hq.phases,
    hp.transfer,hq.transfer,hp.entropy,hq.entropy,hp.closure x hx,hq.closure x hx,
    seeded_form hp hx,seeded_form hq hx,he]

theorem unique_seed (h : Schedule u) (hc : seedDense u) (hp : Seeded u p)
    (hq : Seeded u q) : equalFields p q :=
  fun _ hx => same_fields hp hq hx
    ((determined_seed h hc hp hx).trans (determined_seed h hc hq hx).symm)

theorem missing_seed (h : Schedule u) (hc : ¬seedDense u) :
    ∃ p q : State, Seeded u p ∧ Seeded u q ∧ ¬equalFields p q := by
  obtain ⟨z,hz,hn⟩ := not_subset.mp hc
  have hz' : z ∉ identified u := fun e => hn (subset_closure e)
  have hb : beta z ≠ 0 := fun e => hz' ⟨hz,.inl e⟩
  have hu : u z = 0 := (le_of_not_gt fun e => hz' ⟨hz,.inr e⟩).antisymm (h.nonneg z hz)
  obtain ⟨r,hr,hrb⟩ := Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl) z hn
  let a := fun y => bump z r y - u y
  have ha : SpatialTime a := by
    refine ⟨(bump_c1 z r).sub h.smooth,fun y t => ?_⟩
    simp [a,h.spatial,bump,line]
  have hi (y : X) (hy : y ∈ box) : start (-a y) = (u y)^2 := by
    by_cases he : bump z r y = 0
    · simp [a,he,start,max_eq_left (h.nonneg y hy)]
    have h0 : u y = 0 := by
      apply le_antisymm _ (h.nonneg y hy)
      by_contra! hyp
      have hm : line y (z 0) ∈ identified u :=
        ⟨line_box hy ⟨hz.1,hz.2.1⟩,.inr (by rwa [h.spatial])⟩
      have ht := bump_support hr he (z 0)
      rw [line_self] at ht
      exact hrb (mem_ball.mpr ht) (subset_closure hm)
    have hn' : 0 ≤ bump z r y := sq_nonneg _
    simp [a,h0,start,max_eq_right (neg_nonpos.mpr hn')]
  refine ⟨firstBranch u,lift (deposit a),started h,seed_lift ha hi,?_⟩
  intro he
  have hd := congrArg (fun tup => tup.2.2.1)
    (he (line z 1) (line_box hz (right_mem_Icc.mpr zero_le_one)) 0)
  have hs : a (line z 1) = 1 := by rw [ha.spatial]; simp [a,bump_here,hu]
  simp [values,firstBranch,lift,liftField,deposit,hs,h.spatial,hu,beta_line,start,
    direction, show line z 1 0 = 1 from rfl] at hd
  exact hb hd

/-- Existence holds for all such initial profiles. Uniqueness is
equivalent to density of the locations where the trace is forced. -/
theorem seeded_ibvp (h : Schedule u) :
    (∃ p, Seeded u p) ∧
    ((∀ p q, Seeded u p → Seeded u q → equalFields p q) ↔ seedDense u) := by
  refine ⟨⟨_,started h⟩, ?_, fun hc _ _ => unique_seed h hc⟩
  intro huniq
  by_contra hn
  obtain ⟨p,q,hp,hq,he⟩ := missing_seed h hn
  exact he (huniq p q hp hq)

/-- A prescribed energy change where the exchange vanishes is impossible,
even for boundary values agreeing with the initial trace to first order. -/
theorem impossible_wall {z : X} (hz : z ∈ box) (hs : lateral z) :
    ¬∃ p : State, Medium p ∧ ∀ t ∈ Icc (0:ℝ) 1, gas p (line z t) = 1 + t^2 := by
  rintro ⟨v,hv,he⟩
  have hd := history_at (increment_c1 v hv) (increment_equation v hv) hz
  have hi : increment v (line z 0) = 0 := by
    change gas v (line z 0) - 1 = _
    rw [he _ (left_mem_Icc.mpr zero_le_one)]
    norm_num
  obtain ⟨a,_,ea⟩ := classify (beta_bounds hz).1 zero_le_one hd hi
  have ht := ea 1 (right_mem_Icc.mpr zero_le_one)
  change gas v (line z 1) - 1 = _ at ht
  rw [beta_lateral hs,he _ (right_mem_Icc.mpr zero_le_one)] at ht
  norm_num at ht

end Kasumi.Evolve
#print axioms Kasumi.Evolve.seed_lift
#print axioms Kasumi.Evolve.started
#print axioms Kasumi.Evolve.initial_value
#print axioms Kasumi.Evolve.seeded_form
#print axioms Kasumi.Evolve.forced
#print axioms Kasumi.Evolve.determined_seed
#print axioms Kasumi.Evolve.same_fields
#print axioms Kasumi.Evolve.unique_seed
#print axioms Kasumi.Evolve.missing_seed
#print axioms Kasumi.Evolve.seeded_ibvp
#print axioms Kasumi.Evolve.impossible_wall
