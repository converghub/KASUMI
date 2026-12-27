import PacketBands
import PacketExtract

/-! The physical six-output tie always has a rational generator, including the pressure floor, saturation, and an empty channel family. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))
variable {z₀ r₀ : ℚ} {o : Ordering}

def contacts (n : ℕ) (b d r : ℚ) (P : Fin m → Channel ℚ) : List ℚ :=
  0::shrink (n+2) b d::(List.finRange m).map (fun i => candidate n b r (P i))

theorem touches (hn : 2≤N) (h : Valid C) (ht : point a N C<a.hi) :
    ∃ i, N≤(C i).degree ∧
      sense N (C i).degree (C i).shift ((point a N C-a.lo)/4)=2*(C i).error := by
  have hv := available h hn a
  have hh := (admissible h hn hv).mp le_rfl
  by_contra! he
  exact lt_irrefl _ ((interior h hn hv).mpr
    ⟨ht,fun i hi => lt_of_le_of_ne (hh i) (he i hi)⟩)

include hb hd h
theorem obtains (hr : (r₀:ℝ)=axis a (n+2) (point a (n+2) (liftAll P))) :
    ∃ z∈contacts n b d r₀ P, (z:ℝ)=limitZ a (n+2) (liftAll P) := by
  have hn : 2≤n+2 := by omega
  have hv := available h hn a
  rcases hv.1.eq_or_lt with ht|ht
  · exact ⟨0,List.mem_cons_self,by rw [limitZ,←ht];simp [shrink]⟩
  rcases hv.2.eq_or_lt with he|he
  · refine ⟨shrink (n+2) b d,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    rw [limitZ,he,cast_shrink,hb,hd,depthOf]
  obtain ⟨i,hi,hh⟩ := touches hn h he
  rw [axis,cutoff_value hn hv,←hb] at hr
  have hf := realization (n:=n) (x:=(point a (n+2) (liftAll P)-a.lo)/4)
    (P i) (by linarith only [ht]) (hb.symm ▸ floor_pos a) hr (h.shift i) hi hh
  rw [hb] at hf
  exact ⟨candidate n b r₀ (P i),List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)),hf⟩

theorem tie (hw : w≠0) (hr : (r₀:ℝ)=radius a (n+2) (liftAll P) w) :
    ∃ z∈contacts n b d (r₀/(32*w)) P, passes (n+2) b d w r₀ P z=true := by
  have hn : 2≤n+2 := by omega
  have he : (↑(r₀/(32*w)):ℝ)=axis a (n+2) (point a (n+2) (liftAll P)) := by
    rw [Rat.cast_div,hr,scaled,Rat.cast_mul,Rat.cast_ofNat,mul_div_cancel_left₀]
    have hn' : (w:ℝ)≠0 := by exact_mod_cast hw
    exact mul_ne_zero (by norm_num) hn'
  obtain ⟨z,hz,hc⟩ := obtains hb hd h he
  exact ⟨z,hz,centered hn hb hd h hc w r₀⟩

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.touches
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.obtains
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.tie
