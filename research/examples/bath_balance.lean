import bath_bulk
import bath_transport

/-! For every continuous characteristic solution, tangential momentum
is conserved. The mechanical energy decrease consists of four distinct
losses, with no momentum transfer to a support. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {b t : ℝ} {k : ℝ → ℝ} {u : Flow}

theorem conservation (h : Transport b k u) (ht : t ∈ slab) :
    mass u t = mass u 0 ∧ storeE u t + dragH u t + fluidH k u t +
      solidH k u t + slipH b u t = storeE u 0 := by
  constructor
  · have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => transport_balance (h.cont i) (source_box h i) (h.along i) ht)
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,mass_flux h ht,mass_source,add_zero] at he
    exact sub_eq_zero.mp he
  · have hi (i : Idx) :
        (∫ x in (0:ℝ)..1, (u i t x)^2/2) - (∫ x in (0:ℝ)..1, (u i 0 x)^2/2) =
        (∫ r in (0:ℝ)..t, (u i r 0)^2/2 - (u i r 1)^2/2) + volumeWork 0 1 t (exchange k u i) :=
      transport_balance (v := fun r x => (u i r x)^2/2)
        (((h.cont i).pow 2).div_const 2)
        (exchange_box h i ⟨zero_le_one,le_rfl⟩) (along_square (h.cont i) (source_box h i) (h.along i)) ht
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi i)
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,energy_flux h ht,energy_source h ht] at he
    unfold storeE
    linarith only [he]

theorem energy_falls (h : Transport b k u) (hb : b ∈ slab) (hk : ∀ r ∈ slab, 0 ≤ k r) :
    AntitoneOn (storeE u) slab := by
  intro s hs t ht hst
  obtain ⟨hd,hf,hw,hi⟩ := heat_grows h hb hk hs.1 hst ht
  linarith only [(conservation h ht).2,(conservation h hs).2,hd,hf,hw,hi]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.conservation
#print axioms Kasumi.Bath.energy_falls
