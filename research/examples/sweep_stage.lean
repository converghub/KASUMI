import sweep_solve
import sweep_mesh
import sweep_ledger

noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

structure Frame (ι : Type*) where
  q : ι → ℝ
  s : Damped ι

structure Node (ι : Type*) where
  a : ι
  dt : ℝ
  area : ℝ
  wind : ℝ
  step : 0 < dt
  sign : 0 ≤ area

def driver (M : Mesh ι κ) (s : Frame ι) (b : Node ι) : Driver :=
  ⟨M.mass b.a,b.dt,b.area,s.s.velocity b.a,b.wind,M.hm _,b.step,b.sign⟩

def update (s : Frame ι) (b : Node ι) (x : ℝ) : Frame ι where
  q := move s.q b.a x
  s := ⟨Function.update s.s.velocity b.a (2*(x/b.dt)-s.s.velocity b.a),
    combine s.s.book (receiver b.wind (x/b.dt) (b.dt*b.area) 0)⟩

def total (M : Mesh ι κ) (s : Frame ι) := potential M s.q + motion M s.s.velocity

def Certified (M : Mesh ι κ) (a : ℝ) (s : Frame ι) : Prop :=
  Valid M s.q ∧ Nonnegative s.s.book ∧ Balanced a (total M s) s.s.book ∧ s.s.book.defect = 0

inductive Stage (ι : Type*) where
  | node (b : Node ι)
  | edge (e : Edge ι)

def Advances (M : Mesh ι κ) (s : Frame ι) (t : Frame ι) : Stage ι → Prop
  | .node b => ∃ h : Valid M s.q, ∃ x, Solves (driver M s b) (patch h b.a) x ∧ t = update s b x
  | .edge e => t.q = s.q ∧ Link M.mass e s.s t.s

variable {M : Mesh ι κ} {a : ℝ} {s t : Frame ι}

theorem single (hs : Certified M a s) (b : Stage ι) :
    ∃! t, Advances M s t b := by
  cases b with
  | node b =>
    obtain ⟨x,hx,hu⟩ := solve (driver M s b) (patch hs.1 b.a)
    refine ⟨update s b x,⟨hs.1,x,hx,rfl⟩,?_⟩
    rintro _ ⟨_,y,hy,rfl⟩
    rw [hu y hy]
  | edge e =>
    refine ⟨⟨s.q,exchange M.mass e s.s⟩,⟨rfl,(link_iff _ M.hm e hs.2.1).mpr rfl⟩,?_⟩
    rintro ⟨q,w⟩ ⟨rfl,hw⟩
    have he : w = exchange M.mass e s.s := (link_iff _ M.hm e hs.2.1).mp hw
    rw [he]

theorem conserve (hs : Certified M a s) {b : Stage ι} (hb : Advances M s t b) :
    Certified M a t := by
  obtain ⟨hv,hn,he,hd⟩ := hs
  cases b with
  | edge e =>
    obtain ⟨ht,hw⟩ := hb
    have h := (link_iff _ M.hm e hn).mp hw
    refine ⟨by rw [ht]; exact hv, ?_, ?_, ?_⟩
    · rw [h]
      exact exchange_nonnegative _ e hn
    · rw [total,ht,h]
      exact exchange_balance _ M.hm e hn he
    · rw [h]
      cases e with
      | mk _ _ _ _ _ _ _ c => cases c <;> simp [exchange,exchanged,combine,dissipate,hd]
  | node b =>
    obtain ⟨h,x,⟨hx,hr⟩,rfl⟩ := hb
    refine ⟨(valid_iff h b.a x).mpr hx,
      combine_nonnegative hn (receiver_nonnegative _ _ _ (mul_nonneg b.step.le b.sign)),
      combine_balance he ?_,?_⟩
    · have hf := trial_balance (driver M s b) (patch h b.a) x
      rw [hr,zero_mul,zero_div] at hf
      have hm := motion_change M s.s.velocity b.a (2*(x/b.dt)-s.s.velocity b.a)
      unfold total
      simp only [update,stored_move h,stored_initial h b.a]
      unfold Balanced at hf ⊢
      dsimp only [driver] at hf
      linarith only [hf,hm]
    · change s.s.book.defect + 0 = 0
      rw [hd,add_zero]

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.single
#print axioms Kasumi.FreeBoundary.Material.Sweep.conserve
