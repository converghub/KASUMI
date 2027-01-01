import bath_input

/-! Causality of the input estimate. Only the solution norm is extended
by stopping the clock. The ray equations are used on their actual times. -/
noncomputable section
namespace Kasumi.Bath
open Set Kasumi.Antiplane

def stopped (t : ℝ) (u : Flow) : Flow := fun i s x => u i (min t s) x

variable {t b β m r : ℝ} {A B : ℝ → ℝ} {g : Profile} {u v F : Flow}

theorem stopped_cont (ht : t ∈ slab) (hc : ∀ i, Box 0 1 1 (u i)) :
    ∀ i, Box 0 1 1 (stopped t u i) := by
  intro i
  have h : Continuous (fun p : ℝ × ℝ => (min t p.1,p.2)) :=
    (continuous_const.min continuous_fst).prodMk continuous_snd
  exact (hc i).comp h.continuousOn
    (fun p hp => ⟨⟨le_min ht.1 hp.1.1,(min_le_left _ _).trans ht.2⟩,hp.2⟩)

theorem stopped_bound (ht : t ∈ slab) (hu : Controlled u m) : Controlled (stopped t u) m :=
  fun i _ hs => hu i _ ⟨le_min ht.1 hs.1,(min_le_left _ _).trans ht.2⟩

theorem stopped_estimate (hb : b ∈ slab) (ht : t ∈ slab) (h : RaySystem b u F)
    (hc : Controlled (stopped t F) m) (hi : ∀ i, ∀ x ∈ slab, u i 0 x = 0) :
    Controlled (stopped t u) m := by
  have step (i : Idx) {s x d : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hd : 0 ≤ d)
      (hsd : s+d ≤ t) (hxd : x+d ≤ 1) :
      |u i (s+d) (x+d) - u i s x| ≤ d*m := by
    apply abs_le.mpr
    rw [← mul_neg]
    refine segment_bound h i hs hx hd (hsd.trans ht.2) hxd ?_
    intro z hz
    have hz' := (add_le_add_left hz.2 s).trans hsd
    have hf := hc i (s+z) ⟨add_nonneg hs hz.1,hz'.trans ht.2⟩ (x+z)
      ⟨add_nonneg hx hz.1,by linarith only [hxd,hz.2]⟩
    rw [stopped,min_eq_right hz'] at hf
    exact abs_le.mp hf
  have direct (i : Idx) {s x : ℝ} (hs : s ∈ Icc 0 t) (hx : x ∈ Icc s 1) :
      |u i s x| ≤ s*m := by
    have hy : x-s ∈ slab := ⟨sub_nonneg.mpr hx.1,(sub_le_self x hs.1).trans hx.2⟩
    have he := step i (s := 0) le_rfl hy.1 hs.1 (by simpa using hs.2)
      (by simpa using hx.2)
    simpa only [zero_add,sub_add_cancel,hi i _ hy,sub_zero] using he
  intro i a ha x hx
  let s := min t a
  have hs : s ∈ Icc 0 t := ⟨le_min ht.1 ha.1,min_le_left _ _⟩
  have hm := (abs_nonneg _).trans (hc i a ha x hx)
  refine le_trans ?_ (mul_le_of_le_one_left hm (hs.2.trans ht.2))
  change |u i s x| ≤ s*m
  rcases le_total s x with hx'|hx'
  · exact direct i hs ⟨hx',hx.2⟩
  · have hd : s-x ∈ Icc 0 t := ⟨sub_nonneg.mpr hx',(sub_le_self _ hx.1).trans hs.2⟩
    have ho : |u i (s-x) 0| ≤ (s-x)*m := by
      rw [h.boundary _ ⟨hd.1,hd.2.trans ht.2⟩ i]
      exact scatter_size hb (fun j => direct j hd ⟨hd.2.trans ht.2,le_rfl⟩) i
    have he := step i hd.1 (x := 0) le_rfl hx.1 (by simpa using hs.2) (by simpa using hx.2)
    rw [sub_add_cancel,zero_add] at he
    linarith only [ho,(abs_sub_abs_le_abs_sub _ _).trans he]

theorem input_prefix (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Response b β A g u) (k : Response b β B g v) (ht : t ∈ slab)
    (hr : ∀ s ∈ Icc 0 t, |A s - B s| ≤ r) :
    |storeE u t - storeE v t| ≤ 3*r/4 := by
  have hc := stopped_cont ht h.solves.cont
  have hd := stopped_cont ht k.solves.cont
  have hu := stopped_bound ht (solution_bound hb hβ hg h)
  have hv := stopped_bound ht (solution_bound hb hβ hg k)
  let e := dist (readOn (stopped t u) hc) (readOn (stopped t v) hd)
  have he : 0 ≤ e := dist_nonneg
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans (hr 0 ⟨le_rfl,ht.1⟩)
  have hm := (metric_estimate hc hd he).mp le_rfl
  have ha := drive_error hβ (fun s => A (min t s)) g hc hd hu hv hm
  have hb' := drive_input (A := fun s => A (min t s)) (B := fun s => B (min t s)) hβ g hv
    (fun s hs => hr _ ⟨le_min ht.1 hs.1,min_le_left _ _⟩)
  have hf : Controlled (stopped t (drive β A g u - drive β B g v)) (e/2+r/16) := by
    intro i s hs x hx
    exact (abs_sub_le _ (drive β A g v i (min t s) x) _).trans
      (add_le_add (ha i s hs x hx) (hb' i s hs x hx))
  have hs := stopped_estimate hb ht (ray_diff (run_system h) (run_system k)) hf
    (fun i x hx => by simp [h.initial i x hx,k.initial i x hx])
  have hh : e ≤ e/2+r/16 := (metric_estimate hc hd (by positivity)).mpr hs
  have hw := energy_error hc hd hu hv hm ht
  simp only [storeE,stopped,min_self] at hw
  exact hw.trans (by linarith only [hh])

end Kasumi.Bath
end
#print axioms Kasumi.Bath.stopped_cont
#print axioms Kasumi.Bath.stopped_bound
#print axioms Kasumi.Bath.stopped_estimate
#print axioms Kasumi.Bath.input_prefix
