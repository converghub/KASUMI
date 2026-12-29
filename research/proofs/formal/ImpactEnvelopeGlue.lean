import ImpactEnvelopePiece

/-! A smooth maximum preserving prescribed germs and strict slack at unused points. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {ι : Type*} [Finite ι] {x : ι → E} {fns : ι → E → ℝ}


def FitsAt (x : ι → E) (fns : ι → E → ℝ) (s : Finset ι) (F : E → ℝ) (j : ι) :=
  (j ∈ s → F =ᶠ[𝓝 (x j)] fns j) ∧ (j ∉ s → F (x j) < fns j (x j))

omit [Finite ι] [InnerProductSpace ℝ E] in
theorem add_small {a b : ℝ} (h : a < b) : ∀ᶠ δ in 𝓝 (0 : ℝ), a + δ < b := by
  filter_upwards [eventually_lt_nhds (sub_pos.mpr h)] with δ hd
  linarith

omit [Finite ι] in
theorem glue_test {s : Finset ι} {i : ι} (hi : i ∉ s)
    (hg : Good K g) (H : ∀ j, FitsAt x fns s g j)
    (hf : Good K f) (he : f =ᶠ[𝓝 (x i)] fns i)
    (hl : ∀ j, i ≠ j → f (x j) < fns j (x j)) (j : ι) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
      FitsAt x fns (s.cons i hi) (mix δ f g) j := by
  by_cases h : j = i
  · subst j
    have hb := (H i).2 hi
    rw [← he.eq_of_nhds] at hb
    filter_upwards [add_small hb] with δ hd hδ
    refine ⟨fun _ => (mix_left hδ (hf _).smooth.continuousAt
      (hg _).smooth.continuousAt hd).trans he, ?_⟩
    exact fun hn => (hn (Finset.mem_cons.mpr (.inl rfl))).elim
  by_cases h' : j ∈ s
  · have eq := (H j).1 h'
    have hb := hl j (Ne.symm h)
    rw [← eq.eq_of_nhds] at hb
    filter_upwards [add_small hb] with δ hd hδ
    refine ⟨fun _ => (mix_right hδ (hf _).smooth.continuousAt
      (hg _).smooth.continuousAt hd).trans eq, ?_⟩
    exact fun hn => (hn (Finset.mem_cons.mpr (.inr h'))).elim
  · have hb := max_lt (hl j (Ne.symm h)) ((H j).2 h')
    filter_upwards [add_small hb] with δ hd hδ
    refine ⟨fun hm => ?_, fun _ => (join_bounds hδ _ _).2.trans_lt hd⟩
    exact ((Finset.mem_cons.mp hm).elim h h').elim

theorem glue (ho : IsOpen K) (hc : Convex ℝ K)
    (hf : ∀ i, Germ K (fns i) (x i)) (hs : Separated x fns)
    (s : Finset ι) (hn : s.Nonempty) :
    ∃ F, Good K F ∧ ∀ j, FitsAt x fns s F j := by
  induction hn using Finset.Nonempty.cons_induction with
  | singleton i =>
    obtain ⟨F, hF, he, hl⟩ := piece ho hc hf hs i
    refine ⟨F, hF, fun j => ⟨?_, ?_⟩⟩
    · intro h
      rw [Finset.mem_singleton.mp h]
      exact he
    · exact fun h => hl j fun eq => h (Finset.mem_singleton.mpr eq.symm)
  | cons i s hi _ ih =>
    obtain ⟨g,hg,H⟩ := ih
    obtain ⟨f,hf',he,hl⟩ := piece ho hc hf hs i
    have ev := eventually_all.mpr (glue_test hi hg H hf' he hl)
    obtain ⟨δ, hδ, hm, _⟩ := choose_small ev zero_lt_one
    exact ⟨mix δ f g, fun p => mix_good hc hδ (hf' p) (hg p), fun j => hm j hδ⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.add_small
#print axioms Kasumi.Impact.Envelope.glue_test
#print axioms Kasumi.Impact.Envelope.glue
