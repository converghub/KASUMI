import release_wave
import release_selection

/-! Joining the outgoing waves at the material interface.
All choices share both the complete initial state and the test data. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def surface (g : ℝ) := contact air water 1 0 g
def interface (b : Branch) := contact water solid (contactP b) (contactU b) 0
def tailWaves (b : Branch) := if b.val = x then [] else [leading b]
def pattern (b : Branch) (g : ℝ) :=
  surface g :: back b :: interface b :: retreat b :: tailWaves b
def start (g : ℝ) : List Front := [surface g,⟨lake,far,0,0,0⟩]

theorem seams (b : Branch) :
    (back b).r = (interface b).l ∧ (interface b).r = (retreat b).l ∧
    (retreat b).r = (leading b).l := by
  have he := matched b
  unfold mismatch at he
  simp [back,interface,contact,reflected,contactP,contactU,retreat,leading,axialWave,
    water_jump (post (bracket b)).1,middle]
  linarith only [he]

theorem direct_end (b : Branch) (h : b.val = x) : (retreat b).r = far := by
  simp [retreat,axialWave,middle,h,far]

theorem connected (b : Branch) (g : ℝ) : joined gasState far (pattern b g) := by
  obtain ⟨hw,hs,hf⟩ := seams b
  refine ⟨rfl,rfl,hw,hs,?_⟩
  by_cases h : b.val = x
  · rw [tailWaves,if_pos h]
    exact direct_end b h
  · rw [tailWaves,if_neg h]
    exact ⟨hf,rfl⟩

theorem compatible (b : Branch) (g : ℝ) : ∀ f ∈ pattern b g, Fits f := by
  simp only [pattern,List.forall_mem_cons]
  refine ⟨contact_fit ..,(back_ok b).1,contact_fit ..,(retreat_ok b).1,?_⟩
  unfold tailWaves
  split
  · simp
  · next h => simpa using (leading_ok b h).1

theorem strict_losses (b : Branch) (g : ℝ) :
    ∀ f ∈ pattern b g, f.d ≠ 0 → 0 < f.heat := by
  simp only [pattern,List.forall_mem_cons]
  refine ⟨fun h => (h rfl).elim,fun _ => (back_ok b).2,fun h => (h rfl).elim,
    fun _ => (retreat_ok b).2,?_⟩
  unfold tailWaves
  split
  · simp
  · next h =>
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => (leading_ok b h).2,by simp⟩

theorem arrangement (b : Branch) {g t : ℝ} (hg : g ≤ -1) (ht : t ∈ Icc 0 1) :
    ordered t g (pattern b g) := by
  obtain ⟨ha,hb,hr,hj,hk⟩ := wave_speeds b
  have hw : g ≤ (back b).d*t := by
    linarith only [hg,mul_le_mul_of_nonneg_right ha.le ht.1,ht.2]
  have hu := mul_nonpos_of_nonpos_of_nonneg hb.le ht.1
  have hv := mul_nonneg hr.le ht.1
  have ea : point (surface g) t = g := by simp [surface,contact,point]
  have eb : point (back b) t = (back b).d*t := zero_add _
  have ec : point (interface b) t = 0 := by simp [interface,contact,point]
  have ed : point (retreat b) t = (retreat b).d*t := zero_add _
  have ee : point (leading b) t = (leading b).d*t := zero_add _
  simp only [pattern,ordered,ea,eb,ec,ed]
  refine ⟨le_rfl,hw,hu,hv,?_⟩
  unfold tailWaves
  split
  · trivial
  · next h =>
    rw [ordered,ee]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hj,hk h]) ht.1,trivial⟩

theorem common_trace (b : Branch) (g : ℝ) (V : Trace → ℝ) (F : ℝ → ℝ) :
    weighted V F (pattern b g) 0 = weighted V F (start g) 0 := by
  obtain ⟨hw,hs,hf⟩ := seams b
  have ha : (back b).l = lake := rfl
  have hb : (leading b).r = far := rfl
  have ho : (back b).origin = 0 := rfl
  have hi : (interface b).origin = 0 := rfl
  have hr : (retreat b).origin = 0 := rfl
  have hl : (leading b).origin = 0 := rfl
  unfold pattern tailWaves
  split
  · next h =>
    simp only [weighted,start,point,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      mul_zero,add_zero,ho,hi,hr,ha,hw,hs,direct_end b h]
    change _ = _ + (V far - V lake)*F 0
    ring
  · simp only [weighted,start,point,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      mul_zero,add_zero,ho,hi,hr,hl,ha,hb,hw,hs,hf]
    change _ = _ + (V far - V lake)*F 0
    ring

structure Evolution (g : ℝ) (fs : List Front) : Prop where
  states : joined gasState far fs
  jumps : ∀ f ∈ fs, Fits f
  strict : ∀ f ∈ fs, f.d ≠ 0 → 0 < f.heat
  order : ∀ t ∈ Icc (0:ℝ) 1, ordered t g fs
  initial : ∀ V F, weighted V F fs 0 = weighted V F (start g) 0
  balance : ∀ w z, ∀ t ∈ Icc (0:ℝ) 1, (∫ τ in (0:ℝ)..t, rate w z fs τ) =
    pairing w z fs t - pairing w z (start g) 0

theorem evolution (b : Branch) {g : ℝ} (hg : g ≤ -1) : Evolution g (pattern b g) := by
  refine ⟨connected b g,compatible b g,strict_losses b g,fun _ => arrangement b hg,
    common_trace b g,?_⟩
  intro w z t _
  rw [weak_interval w z (compatible b g)]
  exact congrArg (fun a => pairing w z (pattern b g) t - a)
    (common_trace b g (value w) (fun x => ∫ y in x..z.upper, z.φ y))

theorem selected : Scattering (contactP direct) (contactU direct)
    [back direct] [retreat direct] := by
  have hp := (post (bracket direct)).2
  obtain ⟨h₁,h₂,_⟩ := water_lax hp.1 hp.2
  obtain ⟨h₃,h₄⟩ := direct_lax (bracket direct)
  refine ⟨hp.1.le,⟨rfl,(seams direct).1⟩,
    ⟨(seams direct).2.1,direct_end direct rfl⟩,
    ⟨_,le_rfl,trivial⟩,⟨?_,trivial⟩,?_,?_⟩
  · rw [point,mul_one]
    exact (le_of_lt (wave_speeds direct).2.2.1).trans_eq (zero_add _).symm
  · simp only [ClassicalFan,List.forall_mem_cons]
    refine ⟨⟨rfl,(back_ok direct).1,neg_lt_neg h₂,?_⟩,by simp⟩
    change -speed water 1 (contactP direct) < -cw (J water 1)
    rw [J_base]
    exact neg_lt_neg h₁
  · simp only [ClassicalFan,List.forall_mem_cons]
    refine ⟨⟨rfl,(retreat_ok direct).1,?_,?_⟩,by simp⟩
    · change sound (J solid (P x)) < S x (root direct)
      rwa [recovered start_stretch]
    · change S x (root direct) < sound (J solid (P (root direct)))
      rwa [recovered (post (bracket direct)).1]

theorem forced {p u : ℝ} {l r : List Front} (h : Scattering p u l r) :
    p = contactP direct ∧ u = contactU direct ∧ l = [back direct] ∧ r = [retreat direct] :=
  selection h selected

end Kasumi.Release
end
#print axioms Kasumi.Release.seams
#print axioms Kasumi.Release.direct_end
#print axioms Kasumi.Release.connected
#print axioms Kasumi.Release.compatible
#print axioms Kasumi.Release.strict_losses
#print axioms Kasumi.Release.arrangement
#print axioms Kasumi.Release.common_trace
#print axioms Kasumi.Release.evolution
#print axioms Kasumi.Release.selected
#print axioms Kasumi.Release.forced
