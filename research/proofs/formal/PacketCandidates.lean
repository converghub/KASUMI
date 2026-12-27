import PacketBoundary

/-! For a strict comparison the compact enclosure eventually separates. Only the exceptional equality case needs an algebraic certificate. -/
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

def endpoints (N : ℕ) (b d : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  let X := steps N b d P k
  [X.1,X.2]

def candidates (n : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) : ℕ → List ℚ
  | 0 => [0,shrink (n+2) b d]
  | 1 => endpoints (n+2) b d P 32
  | 2 => contacts n b d (r/(32*w)) P
  | j+3 => endpoints (n+2) b d P (64*2^j)

def attempt (n : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (j : ℕ) :=
  (candidates n b d w r P j).find? (passes (n+2) b d w r P)

theorem enough {y : ℝ} (hy : 0<y) : ∃ j : ℕ, (1:ℝ)/10/2^(64*2^j : ℕ)<y := by
  let j := Hermite.depth (1/10) y
  refine ⟨j,lt_of_le_of_lt ?_ (Hermite.enough (1/10) hy)⟩
  have hh : j<2^j := Nat.lt_two_pow_self
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show j≤64*2^j from by omega))

include hn hb hd h
theorem separated (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a))
    (he : 1/10/2^k< |radius a N (liftAll P) (w:ℝ)-(r₀:ℝ)|) :
    ∃ z∈endpoints N b d P k, passes N b d w r₀ P z=true := by
  obtain ⟨⟨hl,hr⟩,hh⟩ := bounded hn hb hd h ht k
  rcases lt_abs.mp he with hu|hu
  · have hx : r₀<(band N b d w P k).1 := by
      have hx' : (r₀:ℝ)<((band N b d w P k).1:ℝ) := by linarith only [hu,hr,hh]
      exact_mod_cast hx'
    exact ⟨_,List.mem_cons_self,left_pass hn hb hd h hx⟩
  have hx : (band N b d w P k).2<r₀ := by
    have hx' : ((band N b d w P k).2:ℝ)<(r₀:ℝ) := by linarith only [hu,hl,hh]
    exact_mod_cast hx'
  exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,right_pass hn hb hd h hx⟩

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.enough
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.separated
