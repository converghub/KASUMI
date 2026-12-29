import ImpactEnvelopeFinite

/-! Realization of an arbitrary admissible first jet, and the exact alternatives at a new point. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}


theorem jet (ho : IsOpen K) (p : E) (u : ℝ) {L : Dual E} (hL : L ∈ K) :
    ∃ f, Good K f ∧ f p = u ∧ fderiv ℝ f p = L := by
  obtain ⟨a, ha, hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hL)
  let g : E → ℝ := fun x => L (x-p) + (u+a/4)
  have hg : fderiv ℝ g p = L :=
    ((L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).add_const (u+a/4)).fderiv
  have hr : fderiv ℝ (radius p (1/4)) p = 0 := by
    ext v
    rw [radius_fderiv _ _ _ (by norm_num)]
    simp
  refine ⟨cap g p a 1, cap_good ha zero_lt_one (by rw [hg]; exact hk), ?_, ?_⟩
  · simp only [cap_center g p a zero_lt_one, g, sub_self, map_zero]
    ring
  · rw [cap_gradient g p a zero_lt_one, hg, hr, smul_zero, add_zero]

variable {ι : Type*} [Finite ι] {x : ι → E} {fns : ι → E → ℝ}
variable {u : ℝ} {L : Dual E}

def Slices (x : ι → E) (fns : ι → E → ℝ) (p : E) (u : ℝ) (L : Dual E) :=
  ∀ i, tangent (fns i) (x i) p < u ∧ u + L (x i-p) < fns i (x i)

theorem add_jet (ho : IsOpen K) (hc : Convex ℝ K)
    (hf : ∀ i, Germ K (fns i) (x i)) (hs : Separated x fns)
    (hL : L ∈ K) (st : Slices x fns p u L) :
    ∃ F, Good K F ∧ Agrees x fns F ∧ F p = u ∧ fderiv ℝ F p = L := by
  obtain ⟨g, hg, he, hd⟩ := jet ho p u hL
  let pts : Option ι → E := fun j => Option.elim j p x
  let vals : Option ι → E → ℝ := fun j => Option.elim j g fns
  have G : ∀ i, Germ K (vals i) (pts i) := by
    rintro (_ | i)
    · exact Eventually.of_forall hg
    · exact hf i
  have S : Separated pts vals := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · change tangent g p (x j) < fns j (x j)
      rw [tangent, he, hd]
      exact (st j).2
    · change tangent (fns i) (x i) p < g p
      rw [he]
      exact (st i).1
    · exact hs _ _ fun h => hij (congrArg some h)
  letI := Fintype.ofFinite ι
  obtain ⟨F, hF, hA⟩ := interpolate ho hc G S
  have h0 : F =ᶠ[𝓝 p] g := hA none
  exact ⟨F,hF,fun i => hA (some i), h0.eq_of_nhds.trans he, h0.fderiv_eq.trans hd⟩

omit [Finite ι] in
theorem jet_bounds {D : Set E} (hd : Convex ℝ D) (hx : ∀ i, x i ∈ D)
    (hp : p ∈ D) (hn : ∀ i, x i ≠ p)
    (hf : ∀ y ∈ D, GoodAt K f y) (he : Agrees x fns f) :
    Slices x fns p (f p) (fderiv ℝ f p) := by
  intro i
  rw [← tangent_congr (he i), ← (he i).eq_of_nhds]
  exact ⟨strict_support hd hf (hx i) hp (hn i), strict_support hd hf hp (hx i) (hn i).symm⟩

theorem jet_iff (ho : IsOpen K) (hc : Convex ℝ K)
    (hf : ∀ i, Germ K (fns i) (x i)) (hs : Separated x fns) (hn : ∀ i, x i ≠ p) :
    (∃ F, Good K F ∧ Agrees x fns F ∧ F p = u ∧ fderiv ℝ F p = L) ↔
      L ∈ K ∧ Slices x fns p u L := by
  constructor
  · rintro ⟨f,hf',he,rfl,rfl⟩
    exact ⟨(hf' p).gradient, jet_bounds convex_univ (fun _ => mem_univ _)
      (mem_univ _) hn (fun y _ => hf' y) he⟩
  · exact fun h => add_jet ho hc hf hs h.1 h.2

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.jet
#print axioms Kasumi.Impact.Envelope.add_jet
#print axioms Kasumi.Impact.Envelope.jet_bounds
#print axioms Kasumi.Impact.Envelope.jet_iff
