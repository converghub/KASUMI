import reaction_shock

/-! The boundary stage uses the local piston traces. Its reversible
compression and shock heating have separate entries. A signed work
defect is kept out of the five irreversible channels. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Kasumi.Reaction

def kinetic (m v : ℝ) := m*v^2/2

def reversible (r : ℝ) :=
  mach (max r 0) * (3*(mach (max r 0))^2/((mach (max r 0))^2+2)-1)/2

def supply (U w : ℝ) := push (U-w)*w + max (U-w) 0*(1+push (U-w))/2

structure Ledger where
  shock : ℝ
  drag : ℝ
  fluid : ℝ
  solid : ℝ
  slip : ℝ
  rev : ℝ
  input : ℝ
  defect : ℝ

def Balanced (a b : ℝ) (q : Ledger) : Prop :=
  b - a + q.shock + q.drag + q.fluid + q.solid + q.slip + q.rev = q.input + q.defect

def Nonnegative (q : Ledger) : Prop :=
  0 ≤ q.shock ∧ 0 ≤ q.drag ∧ 0 ≤ q.fluid ∧ 0 ≤ q.solid ∧ 0 ≤ q.slip ∧ 0 ≤ q.rev

def empty : Ledger := ⟨0,0,0,0,0,0,0,0⟩

def combine (r s : Ledger) : Ledger :=
  ⟨r.shock+s.shock,r.drag+s.drag,r.fluid+s.fluid,r.solid+s.solid,r.slip+s.slip,
    r.rev+s.rev,r.input+s.input,r.defect+s.defect⟩

def receiver (U w scale err : ℝ) : Ledger :=
  ⟨scale*heat (U-w),0,0,0,0,scale*reversible (U-w),scale*supply U w,err⟩

theorem empty_balance (a : ℝ) : Balanced a a empty := by
  simp [Balanced,empty]

theorem empty_nonnegative : Nonnegative empty := by
  simp [Nonnegative,empty]

theorem combine_balance {a b c : ℝ} {r s : Ledger} (hr : Balanced a b r) (hs : Balanced b c s) :
    Balanced a c (combine r s) := by
  unfold Balanced at *
  dsimp only [combine]
  linarith only [hr,hs]

theorem combine_nonnegative {r s : Ledger} (hr : Nonnegative r) (hs : Nonnegative s) :
    Nonnegative (combine r s) := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  obtain ⟨u,v,w,x,y,z⟩ := hs
  exact ⟨add_nonneg a u,add_nonneg b v,add_nonneg c w,add_nonneg d x,
    add_nonneg e y,add_nonneg f z⟩

theorem reversible_nonneg (r : ℝ) : 0 ≤ reversible r := by
  have hm := mach_one (le_max_right r 0)
  have ha : 1 ≤ 3*(mach (max r 0))^2/((mach (max r 0))^2+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hm]
  exact div_nonneg (mul_nonneg (zero_le_one.trans hm) (sub_nonneg.mpr ha)) (by norm_num)

theorem no_compression {r : ℝ} (hr : r ≤ 0) :
    push r = 0 ∧ heat r = 0 ∧ reversible r = 0 := by
  have hz : mach 0 = 1 := by nlinarith only [mach_eq 0,mach_one (r := 0) le_rfl]
  exact ⟨(closed hr).1,(closed hr).2,by norm_num [reversible,max_eq_right hr,hz]⟩

theorem compression_internal {r : ℝ} (hr : 0 ≤ r) :
    reversible r + heat r = r*(1+push r)/2 := by
  have h := piston_power 0 0 0 hr
  rw [piston_rev] at h
  rw [reversible,max_eq_left hr]
  dsimp only [downstream] at h
  linarith only [h]

theorem compression_traces (U b d : ℝ) {r : ℝ} (h : 0 < r) :
    let L := upstream U b d
    let R := downstream U b d r h.le
    let D := U-mach r
    FrontHeat.Admissible pistonGas normal D L R ∧
    FrontHeat.rev pistonGas normal D L R = reversible r ∧
    FrontHeat.shock pistonGas normal D L R = heat r ∧
    0 < heat r ∧
    0 < FrontHeat.entropyFlux pistonGas normal D R - FrontHeat.entropyFlux pistonGas normal D L :=
  ⟨piston_admissible U b d h.le,by rw [piston_rev,reversible,max_eq_left h.le]; rfl,
    piston_heat U b d h.le,heat_strict h,piston_entropy U b d h⟩

theorem power_split (U w : ℝ) :
    push (U-w)*w + reversible (U-w) + heat (U-w) = supply U w := by
  rw [supply,add_assoc]
  rcases le_total 0 (U-w) with h|h
  · rw [max_eq_left h,compression_internal h]
  · obtain ⟨_,hq,hr⟩ := no_compression h
    simp [hr,hq,max_eq_right h]

theorem receiver_balance {a b U w scale err : ℝ} (h : b-a = scale*(push (U-w)*w) + err) :
    Balanced a b (receiver U w scale err) := by
  dsimp only [Balanced,receiver]
  rw [h,← power_split]
  ring

theorem receiver_nonnegative (U w err : ℝ) {scale : ℝ} (hs : 0 ≤ scale) :
    Nonnegative (receiver U w scale err) :=
  ⟨mul_nonneg hs (heat_nonneg _),le_rfl,le_rfl,le_rfl,le_rfl,
    mul_nonneg hs (reversible_nonneg _)⟩

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.empty_balance
#print axioms Kasumi.FreeBoundary.Material.Sweep.empty_nonnegative
#print axioms Kasumi.FreeBoundary.Material.Sweep.combine_balance
#print axioms Kasumi.FreeBoundary.Material.Sweep.combine_nonnegative
#print axioms Kasumi.FreeBoundary.Material.Sweep.reversible_nonneg
#print axioms Kasumi.FreeBoundary.Material.Sweep.no_compression
#print axioms Kasumi.FreeBoundary.Material.Sweep.compression_internal
#print axioms Kasumi.FreeBoundary.Material.Sweep.compression_traces
#print axioms Kasumi.FreeBoundary.Material.Sweep.power_split
#print axioms Kasumi.FreeBoundary.Material.Sweep.receiver_balance
#print axioms Kasumi.FreeBoundary.Material.Sweep.receiver_nonnegative
