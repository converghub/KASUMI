import PressureWorkContact

/-! Two distinct maxima force a common endpoint pressure and constant work over the entire storage segment. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

variable {b t : ℝ} (hb : b ∈ Domain) (ht : t ∈ Domain)

include hs hw

include hb ht in
theorem rigid_peak (hn : b ≠ t) (hx : PeakAt (workAt g k u p f) b)
    (hy : PeakAt (workAt g k u p f) t) :
    (∃ z, Solves g u z ∧ Solves k u z ∧ rate g k p z=0) ∧
      ∀ y ∈ Domain, workAt g k u p f y=workAt g k u p f b := by
  obtain ⟨q,hq⟩ := (support_iff_peak g k hs hw p f hb).mp hx
  have hu := rate_upper g k hs hw p f hb hq.1 t ht
  have hlo := hy b hb
  have hle := support_rate g k p hq ht
  have hl : (t-b)*rate g k p q=0 := by linarith only [hu,hlo,hle]
  have hr := (mul_eq_zero.mp hl).resolve_left (sub_ne_zero.mpr hn.symm)
  have he := (contact_iff g k hs hw p f hb ht hq.1).mp (by linarith only [hu,hlo,hl])
  obtain ⟨hg,hk⟩ := shared_pressure g k hs hb ht hq.1 hn he
  refine ⟨⟨q,hg,hk,hr⟩,?_⟩
  intro y hy
  have he' := (contact_iff g k hs hw p f hb hy hq.1).mpr (shared_all g k hs hy hg hk)
  rwa [hr,mul_zero,add_zero] at he'

theorem unique_or_constant (u : Vec E) :
    (∃! b, b ∈ Domain ∧ PeakAt (workAt g k u p f) b) ∨
      ∀ b ∈ Domain, workAt g k u p f b=workAt g k u p f 0 := by
  obtain ⟨t,ht,hm⟩ := peak_exists (exact_cuts g k hs hw u p f) (fun _ _ => zero_div _)
  by_cases hy : ∀ b, b ∈ Domain ∧ PeakAt (workAt g k u p f) b → b=t
  · exact Or.inl ⟨t,⟨ht,hm⟩,hy⟩
  push_neg at hy
  obtain ⟨b,⟨hb,hp⟩,hn⟩ := hy
  have hc := (rigid_peak g k hs hw p f hb ht hn hp hm).2
  exact Or.inr (fun y hy => (hc y hy).trans (hc 0 ⟨le_rfl,zero_le_one⟩).symm)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.rigid_peak
#print axioms Kasumi.PressureWork.unique_or_constant
