import FiniteWidthRigidity

/-! A sharp minimax theorem, with uniqueness up to constants, and the exact largest width where the fixed-step formula works. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic

def Offered (n : ℕ) (d A : ℝ) := ∃ p, Lobe.admissible n p ∧ Budget p 1 d A

theorem budget_up (h : Budget p B d A) (he : A≤v) : Budget p B d v :=
  fun x y hx hxy hy hw => (h x y hx hxy hy hw).trans he

theorem budget_down (h : Budget p B d A) (he : v≤d) : Budget p B v A :=
  fun x y hx hxy hy hw => h x y hx hxy hy (hw.trans he)

theorem budget_const (p : ℝ[X]) (B d A c : ℝ) : Budget (p+C c) B d A ↔ Budget p B d A := by
  simp [Budget,eval_add,eval_C]

theorem exact_family (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p) :
    Budget p 1 d (amount n d) ↔ Eligible n d ∧ ∃ c : ℝ, p=design n d+C c := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := rigid hn hd hp h
    rw [hc,budget_const,designed_iff hn hd] at h
    exact ⟨h,_,hc⟩
  rintro ⟨h,c,rfl⟩
  rwa [budget_const,designed_iff hn hd]

theorem attainable (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) :
    Offered n d (amount n d) ↔ Eligible n d := by
  constructor
  · rintro ⟨p,hp,hb⟩
    exact ((exact_family hn hd hp).mp hb).1
  exact fun h => ⟨design n d,design_monic hn hd,(designed_iff hn hd).mpr h⟩

theorem floor_bound (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) (h : Offered n d A) :
    amount n d≤A := by
  obtain ⟨p,hp,hb⟩ := h
  by_contra! hh
  obtain ⟨c,hc⟩ := rigid hn hd hp (budget_up hb hh.le)
  rw [hc,budget_const] at hb
  have hu := hb 0 d le_rfl hd.1.le hd.2.le (by simp)
  rw [design_hit hd] at hu
  exact (not_le_of_gt hh) hu

theorem optimal (hn : 1≤n) (h : Eligible n d) :
    IsLeast {A : ℝ | Offered n d A} (amount n d) :=
  ⟨(attainable hn h.1).mpr h,fun _ ha => floor_bound hn h.1 ha⟩

theorem sharp_cutoff (hn : 1≤n) (hr : Critical n r) (hd : d∈Ioo (0:ℝ) 1) :
    IsLeast {A : ℝ | Offered n d A} (amount n d) ↔ d≤r/(1+r) := by
  rw [←critical_width hn hr hd]
  exact ⟨fun h => (attainable hn hd).mp h.1,optimal hn⟩

theorem requested (hn : 1≤n) (hd : 0<d) (hs : d≤1/(2*(n:ℝ)^2)) :
    IsLeast {A : ℝ | Offered n d A} (2*(n+1:ℝ)*d*(1-d)^n/4^n) := by
  rw [show 2*(n+1:ℝ)*d*(1-d)^n/4^n=amount n d by rw [amount,Lobe.lip,effective];ring]
  exact optimal hn (requested_width hn hd hs)

theorem above (hn : 1≤n) (hr : Critical n r) (hd : d∈Ioo (0:ℝ) 1)
    (hh : r/(1+r)<d) (ha : Offered n d A) : amount n d<A := by
  refine (floor_bound hn hd ha).lt_of_ne ?_
  intro he
  exact (not_le_of_gt hh) ((critical_width hn hr hd).mp ((attainable hn hd).mp (he.symm ▸ ha)))

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.budget_up
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.budget_down
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.budget_const
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.exact_family
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.attainable
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.floor_bound
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.optimal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sharp_cutoff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.requested
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.above
