import PacketCandidates

/-! The one-rational checker is sound and complete for each of the three answers. The search terminates even when the true limiting pressure is exactly at a rational threshold. -/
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

def Ends (n : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) :=
  ∃ j, (attempt n b d w r P j).isSome=true

def start (n : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ)
    (he : Ends n b d w r P) : ℕ × ℚ :=
  let j := Nat.find he
  (j,(attempt n b d w r P j).get (Nat.find_spec he))

theorem start_pass (he : Ends n b d w r₀ P) :
    passes (n+2) b d w r₀ P (start n b d w r₀ P he).2=true := by
  have hg := Option.get_mem (Nat.find_spec he)
  exact List.find?_some hg

include hb hd h
theorem terminates (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (r₀ : ℚ) :
    Ends n b d w r₀ P := by
  by_cases hw : w=0
  · refine ⟨0,List.find?_isSome.mpr ⟨0,List.mem_cons_self,?_⟩⟩
    rw [passes,verify,if_pos hw]
    rfl
  by_cases he : (r₀:ℝ)=radius a (n+2) (liftAll P) w
  · exact ⟨2,List.find?_isSome.mpr (tie hb hd h hw he)⟩
  obtain ⟨j,hj⟩ := enough (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))
  exact ⟨j+3,List.find?_isSome.mpr (separated (by omega : 2≤n+2) hb hd h ht hj)⟩

theorem finite (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (r₀ : ℚ)
    (he : Ends n b d w r₀ P) :
    verify (n+2) b d w r₀ P (start n b d w r₀ P he).2 =
      some (heatOrder (n+1) b d w r₀ P) := by
  have hn : 2≤n+2 := by omega
  have hw : 0≤w := by exact_mod_cast ht.1
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (start_pass he)
  exact hs.trans (congrArg some (Ray.unique (sound hn hb hd h hw hs) (exact hn hb hd h hw r₀)))

theorem complete (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (r₀ : ℚ) :
    (∃ z : ℚ, verify (n+2) b d w r₀ P z=some o) ↔
    Ray.Rel o (radius a (n+2) (liftAll P) w) (r₀:ℝ) := by
  have hn : 2≤n+2 := by omega
  have hw : 0≤w := by exact_mod_cast ht.1
  refine ⟨fun ⟨_,hh⟩ => sound hn hb hd h hw hh,fun ho => ?_⟩
  have he := terminates (n:=n) hb hd h ht r₀
  exact ⟨_,(finite hb hd h ht r₀ he).trans
    (congrArg some (Ray.unique (exact hn hb hd h hw r₀) ho))⟩

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.start_pass
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.terminates
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.finite
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.complete
