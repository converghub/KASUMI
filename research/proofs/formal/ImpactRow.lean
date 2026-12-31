import ImpactPanel

/-! Arbitrary finite rows of wedges. A connection has two independent
strengths, for reversible work and irreversible heating. Zero-width cells
are legal. Left and right neighbours may both be nonconstant. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge

inductive Row
  | cell (l r : Line) (B : Body)
  | join (L R : Row) (c q : ℝ)

namespace Row

def west : Row → Line
  | cell l _ _ => l
  | join L _ _ _ => L.west

def east : Row → Line
  | cell _ r _ => r
  | join _ R _ _ => R.east

def first : Row → Body
  | cell _ _ B => B
  | join L _ _ _ => L.first

def last : Row → Body
  | cell _ _ B => B
  | join _ R _ _ => R.last

def valid (a b : ℝ) : Row → Prop
  | cell l r B => Panel a b l r B
  | join L R c q => L.valid a b ∧ R.valid a b ∧ L.east = R.west ∧
      OnFace a L.east L.last R.first c q

def volume (f : Line → Line → Body → ℝ) : Row → ℝ
  | cell l r B => f l r B
  | join L R _ _ => L.volume f + R.volume f

def surfaces (g : Line → ℝ → ℝ → ℝ) : Row → ℝ
  | cell _ _ _ => 0
  | join L R c q => L.surfaces g + R.surfaces g + g L.east c q

end Row

variable (a b : ℝ) (j : Channel) (φ : Scalar) (S : Row)

namespace Row

def sectionAt (t : ℝ) := S.volume fun l r u =>
  slice t (pos l t) (pos r t) (test φ (j.flow u))

def side := S.volume fun l r u => walls a b l r (test φ (j.flow u))
def left := face a b S.west (test φ (j.flow S.first))
def right := face a b S.east (test φ (j.flow S.last))
def outward := S.right a b j φ - S.left a b j φ + S.side a b j φ

def weak := S.volume fun l r u =>
  bulk a b l r (Wedge.work φ (j.flow u))
def compression := S.volume fun l r u =>
  bulk a b l r (fun z => φ z * Coupled.reversible u z)
def reversible := S.compression a b φ +
  S.surfaces (fun L c _ => span a b L φ * c)
def heat := S.surfaces (fun L _ q => span a b L φ * q)

end Row

variable {a b j φ S}

namespace Row

theorem west_panel (h : S.valid a b) : ∃ r, Panel a b S.west r S.first := by
  induction S with
  | cell => exact ⟨_,h⟩
  | join L R c q ih _ =>
    rw [valid] at h
    exact ih h.1

theorem east_panel (h : S.valid a b) : ∃ l, Panel a b l S.east S.last := by
  induction S with
  | cell => exact ⟨_,h⟩
  | join L R c q _ ih =>
    rw [valid] at h
    exact ih h.2.1

theorem net {L R : Row} {c q : ℝ} (h : (L.join R c q).valid a b)
    (j : Channel) (hp : ContDiff ℝ 1 φ) :
    R.left a b j φ - L.right a b j φ = j.weight * (span a b L.east φ * (c+q)) := by
  rw [valid] at h
  obtain ⟨hl,hr,e,hs⟩ := h
  obtain ⟨l,hL⟩ := east_panel hl
  obtain ⟨r,hR⟩ := west_panel hr
  rw [←e] at hR
  rw [left,right,←e]
  exact face_source hL hR hs j hp

theorem balance (hab : a < b) (h : S.valid a b) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    S.weak a b j φ + j.weight * (S.reversible a b φ + S.heat a b φ) =
      S.sectionAt j φ b - S.sectionAt j φ a + S.outward a b j φ := by
  induction S with
  | cell l r B =>
    simp only [weak,volume,reversible,compression,surfaces,heat,sectionAt,outward,
      right,east,last,left,west,first,side,add_zero]
    rw [←add_assoc]
    exact Panel.weak h hab j hp
  | join L R c q ihl ihr =>
    have k := net h j hp
    rw [valid] at h
    specialize ihl h.1
    specialize ihr h.2.1
    simp only [weak,volume,reversible,compression,surfaces,heat,sectionAt,outward,
      right,east,last,left,west,first,side] at ihl ihr k ⊢
    linear_combination ihl + ihr - k

theorem heat_nonneg (h : S.valid a b) (hp : ∀ z, 0 ≤ φ z) : 0 ≤ S.heat a b φ := by
  induction S with
  | cell => exact le_rfl
  | join L R c q ihl ihr =>
    rw [valid] at h
    exact add_nonneg (add_nonneg (ihl h.1) (ihr h.2.1))
      (mul_nonneg (span_nonneg a b _ hp) h.2.2.2.nonneg)

theorem zero_wall (S : Row) (a b : ℝ) (j : Channel) (h : Vanishes φ) :
    S.side a b j φ = 0 := by
  induction S with
  | cell => exact walls_zero h
  | join L R c q ihl ihr =>
    change L.side a b j φ + R.side a b j φ = 0
    rw [ihl,ihr,add_zero]

theorem constant (S : Row) (a b : ℝ) (j : Channel) : S.weak a b j 1 = 0 := by
  induction S with
  | cell => exact Apex.constant _ _ _ _ _ _
  | join L R c q ihl ihr =>
    change L.weak a b j 1 + R.weak a b j 1 = 0
    rw [ihl,ihr,add_zero]

end Row

end Kasumi.Impact
#print axioms Kasumi.Impact.Row.west_panel
#print axioms Kasumi.Impact.Row.east_panel
#print axioms Kasumi.Impact.Row.net
#print axioms Kasumi.Impact.Row.balance
#print axioms Kasumi.Impact.Row.heat_nonneg
#print axioms Kasumi.Impact.Row.zero_wall
#print axioms Kasumi.Impact.Row.constant
