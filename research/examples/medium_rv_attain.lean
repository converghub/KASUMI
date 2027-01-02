import medium_rv_flips
import medium_rv_many_bounds
import medium_rv_count
import medium_rv_many_path

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter
open scoped Topology NNReal


theorem attained_flips (m : ℕ) :
    ∃ (l : List ℝ) (T : ℝ), l.length = m+1 ∧ 0 < T ∧
      (∀ s ∈ l, 0 < s ∧ 2*s ≤ T) ∧ blend l T < 0 ∧ Flips (blend l) (2*m+1) T := by
  induction m with
  | zero =>
    have hn : blend [1] 2 < 0 := by norm_num [blend,part]
    have hp : 0 < blend [1] 1 := by norm_num [blend,part]
    exact ⟨[1],2,rfl,by norm_num,by simp,hn,1,by norm_num,show (0:ℝ) < 1 by norm_num,
      mul_neg_of_pos_of_neg hp hn⟩
  | succ m ih =>
    obtain ⟨l,T,hl,ht,hb,he,hf⟩ := ih
    obtain ⟨u,⟨h₁,h₂⟩,h₃,h₄⟩ := (((flip_stable hf (g := fun s => blend (s :: l))
      (late_blend l)).and ((late_blend l T).eventually_lt_const he)).and
      ((eventually_gt_atTop T).and (eventually_gt_atTop (3*(l.length:ℝ))))).exists
    have hu := ht.trans h₃
    have hp := blend_peak l hu (fun s h => ⟨(hb s h).1,(hb s h).2.trans h₃.le⟩) h₄
    have hall : ∀ s ∈ u :: l, 0 < s ∧ 2*s ≤ 2*u := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact ⟨hu,le_rfl⟩
      · exact ⟨(hb s h).1,by linarith [(hb s h).2]⟩
    have hneg := (blend_past (u :: l) (show 0 < 2*u by positivity)
      (fun s h => (hall s h).2)).2 (by simp)
    refine ⟨u :: l,2*u,by simp [hl],by positivity,hall,hneg,?_⟩
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    exact ⟨u,by linarith,⟨T,h₃,h₁,mul_neg_of_neg_of_pos h₂ hp⟩,
      mul_neg_of_pos_of_neg hp hneg⟩

def total_bias (l : List ℝ) (T t : ℝ) :=
  (l.map (fun s => bias T 1 (turnVolume s) (turnEnergy s) (fun _ => 1) t)).sum

theorem sharp_reversals (n : ℕ) (hn : 0 < n) :
    ∃ (l : List ℝ) (T : ℝ) (P : Finset ℝ), l.length = n ∧ 0 < T ∧
      (∀ s ∈ l, Cycle s T 1 (turnVolume s) (fun t => 2*(t-s))
        (turnEnergy s) (fun _ => 1) ∧ ∀ t ≥ 0, 0 < turnEnergy s t) ∧
      (∀ t ∈ Icc 0 T, total_bias l T t = blend l t) ∧
      Flips (blend l) (2*n-1) T ∧ P.card = 2*n-1 ∧
      ∀ t, t ∈ P ↔ t ∈ Ioc 0 T ∧ total_bias l T t = 0 := by
  obtain ⟨l,T,hl,ht,hb,_,hf⟩ := attained_flips (n-1)
  rw [Nat.sub_add_cancel hn] at hl
  rw [show 2*(n-1)+1 = 2*n-1 by omega] at hf
  obtain ⟨P,hp,hz⟩ := flip_roots (blend_continuous l) hf
  have hne : l ≠ [] := by intro h; simp [h] at hl; omega
  refine ⟨l,T,P,hl,ht,fun s hs => ⟨turn_cycle (hb s hs).1 (hb s hs).2,
    fun _ h => turn_energy_pos h⟩,fun _ h => blend_physical l h,hf,hp,fun t => ⟨?_,?_⟩⟩
  · intro h
    have hh := hz t h
    exact ⟨⟨hh.1.1,hh.1.2.le⟩,(blend_physical l (Ioo_subset_Icc_self hh.1)).trans hh.2⟩
  · rintro ⟨h,he⟩
    by_contra hm
    have hx := blend_upper hne (insert t P) (by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | h'
      · exact ⟨h.1,(blend_physical l (Ioc_subset_Icc_self h)).symm.trans he⟩
      · exact ⟨(hz r h').1.1,(hz r h').2⟩)
    rw [hl,Finset.card_insert_of_not_mem hm,hp] at hx
    omega

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.attained_flips
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.sharp_reversals
