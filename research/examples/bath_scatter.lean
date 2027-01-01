import bath_piston

/-! Two branches have different contact parameters. A characteristic
in the unit slab encounters at most one scattering before reaching
its initial value, so the change of parameter is charged only once. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {b c m : ℝ} {u v F H : Flow}

theorem scatter_change {w : Values} (b c : ℝ) (hw : ∀ j, |w j| ≤ 1) (i : Idx) :
    |scatter b w i - scatter c w i| ≤ 2*|b-c| := by
  have ht (j k : Idx) : |turn b (w j) (w k) - turn c (w j) (w k)| ≤ 2*|b-c| := by
    rw [show turn b (w j) (w k) - turn c (w j) (w k) = (w k-w j)*(b-c) by
      unfold turn; ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add (hw k) (hw j)).trans (by norm_num))
  have hz (y : ℝ) : |y-y| ≤ 2*|b-c| := by rw [sub_self,abs_zero]; positivity
  fin_cases i
  · exact hz _
  · exact hz _
  · exact hz _
  · exact ht 2 5
  · exact ht 5 2
  · exact hz _

theorem scatter_stability (hb : b ∈ slab) (h : RaySystem b u F) (k : RaySystem c v H)
    (hi : ∀ i, ∀ x ∈ slab, u i 0 x = v i 0 x) (hv : Controlled v 1) (hf : Near F H m)
    (i : Idx) {t x : ℝ} (ht : t ∈ slab) (hx : x ∈ slab) :
    |u i t x - v i t x| ≤ 2*|b-c| + t*m := by
  have step (j : Idx) {s y d : ℝ} (hs : s ∈ slab) (hy : y ∈ slab) (hd : d ∈ slab)
      (hsd : s+d ≤ 1) (hyd : y+d ≤ 1) :
      |(u j (s+d) (y+d)-v j (s+d) (y+d)) - (u j s y-v j s y)| ≤ d*m := by
    rw [sub_sub_sub_comm,h.along j s hs y hy d hd hsd hyd,k.along j s hs y hy d hd hsd hyd]
    simpa only [sub_zero] using integral_error (e := m) hd.1
      ((ray_slice (h.cont j) hs hy hsd hyd).intervalIntegrable_of_Icc hd.1)
      ((ray_slice (k.cont j) hs hy hsd hyd).intervalIntegrable_of_Icc hd.1)
      (fun z hz => hf j (s+z) ⟨add_nonneg hs.1 hz.1,(add_le_add_left hz.2 _).trans hsd⟩
        (y+z) ⟨add_nonneg hy.1 hz.1,(add_le_add_left hz.2 _).trans hyd⟩)
  have direct (j : Idx) {s y : ℝ} (hs : s ∈ slab) (hy : y ∈ Icc s 1) :
      |u j s y-v j s y| ≤ s*m := by
    have hz : y-s ∈ slab := ⟨sub_nonneg.mpr hy.1,(sub_le_self y hs.1).trans hy.2⟩
    have he := step j (s := 0) ⟨le_rfl,zero_le_one⟩ hz hs (by simpa using hs.2)
      (by simpa using hy.2)
    simpa only [zero_add,sub_add_cancel,hi j _ hz,sub_self,sub_zero] using he
  rcases le_total t x with htx|htx
  · exact (direct i ht ⟨htx,hx.2⟩).trans (le_add_of_nonneg_left (by positivity))
  · have hs : t-x ∈ slab := ⟨sub_nonneg.mpr htx,(sub_le_self _ hx.1).trans ht.2⟩
    have h₀ : |u i (t-x) 0-v i (t-x) 0| ≤ (t-x)*m+2*|b-c| := by
      rw [h.boundary _ hs i,k.boundary _ hs i]
      exact (abs_sub_le _ (scatter b (trace v (t-x)) i) _).trans (add_le_add
        (scatter_near hb (fun j => direct j hs ⟨hs.2,le_rfl⟩) i)
        (scatter_change b c (fun j => hv j _ hs 1 ⟨zero_le_one,le_rfl⟩) i))
    have he := step i hs (y := 0) ⟨le_rfl,zero_le_one⟩ hx (by simpa using ht.2)
      (by simpa using hx.2)
    rw [sub_add_cancel,zero_add] at he
    linarith only [h₀,(abs_sub_abs_le_abs_sub _ _).trans he]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.scatter_change
#print axioms Kasumi.Bath.scatter_stability
