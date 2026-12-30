import ImpactEntropicIntervals

/-! A necessary and sufficient test, computable from the shot, for
global identification by the incident entropy. Failure produces an
open interval of double readings, each with two distinct heat fluxes. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

def identifies (o : Shot) :=
  ∀ a b, Fits o a → Fits o b → a.production o.d = b.production o.d → a = b

def lowerOverlap (o : Shot) := max (leftLimit o) (closed o (edge o))
def upperOverlap (o : Shot) := closed o (vertex o)

variable {o : Shot} {s : ℝ}

theorem single_iff :
    (∃! a, a ∈ solutions o s) ↔
    s ∈ (risingValues o ∪ fallingValues o) \ (risingValues o ∩ fallingValues o) := by
  rw [mem_diff,←range_iff,←double_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨⟨a,ha⟩,?_⟩
    rintro ⟨b,c,hg,he⟩
    have hb := h b (by rw [he]; simp)
    have hc := h c (by rw [he]; simp)
    exact hg.ne (congrArg (fun f : Fluid => f.g.γ) (hb.trans hc.symm))
  rintro ⟨⟨a,ha⟩,hn⟩
  refine ⟨a,ha,fun b hb => ?_⟩
  by_contra h
  have hd {u v : Fluid} (hu : u ∈ solutions o s) (hv : v ∈ solutions o s)
      (hg : u.g.γ < v.g.γ) : False := by
    have he : u ≠ v := fun e => hg.ne (congrArg (fun f : Fluid => f.g.γ) e)
    have hr := exact_fibre hu.1 hv.1 he (hu.2.trans hv.2.symm)
    rw [hu.2] at hr
    exact hn ⟨u,v,hg,hr⟩
  rcases lt_trichotomy a.g.γ b.g.γ with hg|hg|hg
  · exact hd ha hb hg
  · exact h (ha.1.unique hb.1 hg).symm
  exact hd hb ha hg

theorem overlap_interval (hl : halfWidth o < vertex o) (hr : vertex o < edge o) :
    lowerOverlap o < upperOverlap o ∧ Ioo (lowerOverlap o) (upperOverlap o) ⊆
      risingValues o ∩ fallingValues o := by
  have hv := (vertex_bounds o).2.le
  have he := edge_le o
  have h₁ := closed_rising o ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩ hl
  rw [closed_left] at h₁
  have h₂ := closed_falling o ⟨le_rfl,hv⟩ ⟨hr.le,he⟩ hr
  have h₃ := (closed_falling o).antitoneOn ⟨hr.le,he⟩ ⟨hv,le_rfl⟩ he
  rw [closed_right] at h₃
  refine ⟨max_lt h₁ h₂,fun s hs => ?_⟩
  obtain ⟨h₄,h₅⟩ := max_lt_iff.mp hs.1
  rw [mem_inter_iff,risingValues,min_eq_left hr.le]
  exact ⟨⟨h₄,hs.2.le⟩,hr,h₃.trans_lt h₅,h₅.le,hs.2⟩

theorem collision (hl : halfWidth o < vertex o) (hr : vertex o < edge o) :
    ∃ a b : Fluid, Fits o a ∧ Fits o b ∧ a.g.γ < b.g.γ ∧
      a.production o.d = b.production o.d ∧ a.heat o.d < b.heat o.d := by
  obtain ⟨h₁,h₂⟩ := overlap_interval hl hr
  obtain ⟨s,hs,ht⟩ := exists_between h₁
  obtain ⟨a,b,hg,he⟩ := double_iff.mpr (h₂ ⟨hs,ht⟩)
  have ha : a ∈ solutions o s := by rw [he]; simp
  have hb : b ∈ solutions o s := by rw [he]; simp
  exact ⟨a,b,ha.1,hb.1,hg,ha.2.trans hb.2.symm,ha.1.heat_strict hb.1 hg⟩

theorem identifies_iff (o : Shot) :
    identifies o ↔ bend (halfWidth o) ≤ 0 ∨
      0 < o.p ∧ 0 ≤ intercept (halfWidth o) (edge o) := by
  constructor
  · intro hi
    rw [←falling_criterion,←rising_criterion,←vertex_eq]
    by_contra! h
    obtain ⟨a,b,ha,hb,_,he,hh⟩ := collision ((vertex_bounds o).1.lt_of_ne
      (Ne.symm h.1)) h.2
    exact hh.ne ((ha.heat_iff hb).mpr (hi a b ha hb he))
  intro hi a b ha hb he
  have ne {u v : Fluid} (hu : Fits o u) (hv : Fits o v) (h : u.g.γ < v.g.γ) :
      u.production o.d ≠ v.production o.d := by
    rcases hi with hn|⟨hp,hh⟩
    · exact ((orders hu hv h).2 hn).ne'
    exact ((orders hu hv h).1 hp hh).ne
  rcases lt_trichotomy a.g.γ b.g.γ with hg|hg|hg
  · exact (ne ha hb hg he).elim
  · exact ha.unique hb hg
  exact (ne hb ha hg he.symm).elim

theorem zero_base (hp : o.p = 0) : identifies o ↔ inflection ≤ halfWidth o := by
  rw [identifies_iff,falling_criterion,hp]
  simp

theorem nonidentifying_iff (o : Shot) :
    ¬ identifies o ↔ halfWidth o < vertex o ∧ vertex o < edge o := by
  rw [identifies_iff,←falling_criterion,←rising_criterion,←vertex_eq,not_or,not_le]
  exact and_congr_left fun _ => ⟨fun h => (vertex_bounds o).1.lt_of_ne (Ne.symm h),
    fun h => h.ne'⟩

theorem double_interval (h : ¬ identifies o) :
    lowerOverlap o < upperOverlap o ∧ ∀ s ∈ Ioo (lowerOverlap o) (upperOverlap o),
    ∃ a b : Fluid, a.g.γ < b.g.γ ∧ solutions o s = {a,b} ∧ a.heat o.d < b.heat o.d := by
  obtain ⟨hl,hr⟩ := (nonidentifying_iff o).mp h
  obtain ⟨h₁,h₂⟩ := overlap_interval hl hr
  refine ⟨h₁,fun s hs => ?_⟩
  obtain ⟨a,b,hg,he⟩ := double_iff.mpr (h₂ hs)
  have ha : a ∈ solutions o s := by rw [he]; simp
  have hb : b ∈ solutions o s := by rw [he]; simp
  exact ⟨a,b,hg,he,ha.1.heat_strict hb.1 hg⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.single_iff
#print axioms Kasumi.Impact.Entropic.overlap_interval
#print axioms Kasumi.Impact.Entropic.collision
#print axioms Kasumi.Impact.Entropic.identifies_iff
#print axioms Kasumi.Impact.Entropic.zero_base
#print axioms Kasumi.Impact.Entropic.nonidentifying_iff
#print axioms Kasumi.Impact.Entropic.double_interval
