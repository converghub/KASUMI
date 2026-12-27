import PressureWorkDualPeak

/-! Exact minimax duality with attainment, including singular endpoints. One common pressure witnesses any uniform upper threshold, strict or weak. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

include hs hw

theorem minimax (u : Vec E) :
    sSup (workAt g k u p f '' Domain) =
      sInf (Set.range (fun z => worstTrial g k u p z f)) := by
  obtain ⟨b,hb,z,hm,hz⟩ := saddle g k hs hw p f u
  have hg : IsGreatest (workAt g k u p f '' Domain) (workAt g k u p f b) := by
    refine ⟨⟨b,hb,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hm t ht
  have hl : IsLeast (Set.range (fun z => worstTrial g k u p z f)) (workAt g k u p f b) := by
    refine ⟨⟨z,attains g k hs hw p f hz⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact whole_cap g k hs hw p f u x hb
  exact hg.csSup_eq.trans hl.csInf_eq.symm

theorem one_pressure_iff {T : ℝ} :
    (∀ t ∈ Domain, workAt g k u p f t ≤ T) ↔
      ∃ z, error g u p f z ≤ T ∧ error k u p f z ≤ T := by
  constructor
  · intro h
    obtain ⟨b,hb,z,_,hz⟩ := saddle g k hs hw p f u
    exact ⟨z,max_le_iff.mp ((attains g k hs hw p f hz).trans_le (h b hb))⟩
  rintro ⟨z,hx,hy⟩ t ht
  exact (whole_cap g k hs hw p f u z ht).trans (max_le hx hy)

theorem one_pressure_strict {T : ℝ} :
    (∀ t ∈ Domain, workAt g k u p f t < T) ↔
      ∃ z, error g u p f z < T ∧ error k u p f z < T := by
  constructor
  · intro h
    obtain ⟨b,hb,z,_,hz⟩ := saddle g k hs hw p f u
    exact ⟨z,max_lt_iff.mp ((attains g k hs hw p f hz).trans_lt (h b hb))⟩
  rintro ⟨z,hx,hy⟩ t ht
  exact (whole_cap g k hs hw p f u z ht).trans_lt (max_lt hx hy)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.minimax
#print axioms Kasumi.PressureWork.one_pressure_iff
#print axioms Kasumi.PressureWork.one_pressure_strict
