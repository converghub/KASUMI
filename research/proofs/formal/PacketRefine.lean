import PacketFraction

/-! A second exact route uses no matrix at execution time. Finite termination follows from two different stopping arguments: separation or small rational height. -/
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

def proposals (N : ℕ) (b d : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  let X := steps N b d P k
  [X.1,X.2,PressureExact.recover k X.1 X.2]

def round (N : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  (proposals N b d P k).find? (passes N b d w r P)

include hn hb hd h
theorem by_precision (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a))
    (he : 1/10/2^k< |radius a N (liftAll P) (w:ℝ)-(r₀:ℝ)|) :
    (round N b d w r₀ P k).isSome=true := by
  obtain ⟨y,hy,hh⟩ := separated hn hb hd h ht he
  refine List.find?_isSome.mpr ⟨y,?_,hh⟩
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at hy
  simp only [proposals,List.mem_cons]
  exact hy.imp_right (Or.inl ·)

theorem by_height (hz : (z₀:ℝ)=limitZ a N (liftAll P))
    (hk : 4*z₀.den^2<2^k) (w r : ℚ) :
    (round N b d w r P k).isSome=true := by
  refine List.find?_isSome.mpr ⟨smallCandidate N b d P k,by
    simp only [proposals,smallCandidate,List.mem_cons,true_or,or_true],?_⟩
  rw [low_denominator hn hb hd h hz hk]
  exact centered hn hb hd h hz w r

omit hn in
theorem eventually (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (r : ℚ) :
    ∃ j, (round (n+2) b d w r P (16*2^j)).isSome=true := by
  have hn : 2≤n+2 := by omega
  by_cases hw : w=0
  · refine ⟨0,List.find?_isSome.mpr ⟨_,List.mem_cons_self,?_⟩⟩
    rw [passes,verify,if_pos hw];rfl
  by_cases he : (r:ℝ)=radius a (n+2) (liftAll P) w
  · have hr : (↑(r/(32*w)):ℝ)=axis a (n+2) (point a (n+2) (liftAll P)) := by
      rw [Rat.cast_div,he,scaled,Rat.cast_mul,Rat.cast_ofNat,mul_div_cancel_left₀]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hw)
    obtain ⟨z,_,hz⟩ := obtains hb hd h hr
    let j := 4*z.den^2
    have hh : j<2^j := Nat.lt_two_pow_self
    exact ⟨j,by_height hn hb hd h hz (hh.trans_le (Nat.pow_le_pow_right
      (by decide : 0<2) (show j≤16*2^j from by omega))) w r⟩
  obtain ⟨j,hj⟩ := enough (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))
  refine ⟨j+2,by_precision hn hb hd h ht ?_⟩
  rwa [show 16*2^(j+2)=64*2^j by ring]

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.by_precision
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.by_height
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.eventually
