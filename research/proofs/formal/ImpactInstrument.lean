import ImpactRealize

/-! A stronger observation than point samples. Give the estimator all
waves, all fields except temperature, and every geometric tie. It can
even inspect extensions of a smooth branch outside the region where
that branch is used. Only the latent production labels are removed. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

def erase : Row → Row
  | .cell l r B => .cell l r (mask B)
  | .join L R _ _ => .join (erase L) (erase R) 0 0

theorem erase_ends (T : Row) :
    (erase T).west = T.west ∧ (erase T).east = T.east ∧
    (erase T).first = mask T.first ∧ (erase T).last = mask T.last := by
  induction T with
  | cell => exact ⟨rfl,rfl,rfl,rfl⟩
  | join L R c q ihL ihR =>
    exact ⟨ihL.1,ihR.2.1,ihL.2.2.1,ihR.2.2.2⟩

theorem erase_point (T : Row) (z : X) : (erase T).atPoint z = mask (T.atPoint z) := by
  induction T with
  | cell => rfl
  | join L R c q ihL ihR =>
    simp only [erase,Row.atPoint,(erase_ends L).2.1,ihL,ihR]
    split <;> rfl

theorem erase_volume (T : Row) (j : Channel) (F : Line → Line → Current → ℝ) :
    (erase T).volume (fun l r B => F l r (j.flow B)) =
      T.volume (fun l r B => F l r (j.flow B)) := by
  induction T with
  | cell => simp only [erase,Row.volume,channel_mask]
  | join L R c q ihL ihR => exact congrArg₂ (· + ·) ihL ihR

theorem erase_section (T : Row) (j : Channel) (φ : Scalar) (t : ℝ) :
    (erase T).sectionAt j φ t = T.sectionAt j φ t :=
  erase_volume T j (fun l r C => slice t (pos l t) (pos r t) (test φ C))

theorem erase_exterior (a e : ℝ) (j : Channel) (φ : Scalar) (b : Bool) (T : Row) :
    exterior a e j φ b (erase T) = exterior a e j φ b T := by
  obtain ⟨l,r,f,g⟩ := erase_ends T
  simp only [exterior,Row.right,Row.left,l,r,f,g,channel_mask]
  congr 1
  exact erase_volume T j (fun l r C =>
    sign b * side a e l r (test φ C) 2 (if b then 1 else 0) +
    (side a e l r (test φ C) 3 1 - side a e l r (test φ C) 3 0))

structure Capture where
  start : ℝ
  arrival : ℝ
  finish : ℝ
  before : Bool → Bool → Row
  transit : Bool → Bool → Row
  after : Bool → Bool → Row

variable (d : Setup) {S : Stack} (w : Window S)

def terminalRow (b i : Bool) := if S.water.delta S.load < 0 then
    Release.after d w b i else sheet d b i (coupled w)

def record : Capture where
  start := w.start
  arrival := S.arrive
  finish := w.finish
  before := fun b i => erase (sheet d b i (waiting w))
  transit := fun b i => erase (sheet d b i (crossing w))
  after := fun b i => erase (terminalRow d w b i)

def sample (C : Capture) (b i : Bool) (z : X) : Body :=
  if z 0 ≤ C.arrival then
    if z 0 ≤ 0 then (C.before b i).atPoint z else (C.transit b i).atPoint z
  else (C.after b i).atPoint z

def initial (C : Capture) := four fun b i => (C.before b i).sectionAt .caloric 1 C.start
def terminal (C : Capture) := four fun b i => (C.after b i).sectionAt .caloric 1 C.finish
def exposed (C : Capture) := four fun b i =>
  exterior C.start 0 .caloric 1 b (C.before b i) +
  exterior 0 C.arrival .caloric 1 b (C.transit b i) +
  exterior C.arrival C.finish .caloric 1 b (C.after b i)

theorem initial_eq : initial (record d w) = (Solution.ledger d w).first := by
  unfold Solution.ledger
  split <;> simp only [initial,record,erase_section,ledger,Release.ledger,sectionAt,ones]

theorem terminal_eq : terminal (record d w) = (Solution.ledger d w).last := by
  simp only [terminal,record,erase_section,terminalRow,Solution.ledger]
  split <;> rfl

theorem exposed_eq : exposed (record d w) = (Solution.ledger d w).exterior := by
  simp only [exposed,record,erase_exterior,terminalRow,Solution.ledger]
  split <;>
    simp only [ledger,Release.ledger,boundary,timeline,Release.boundary,Release.early,
      outside,four,both,ones] <;> ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.erase_ends
#print axioms Kasumi.Impact.Film.erase_point
#print axioms Kasumi.Impact.Film.erase_volume
#print axioms Kasumi.Impact.Film.erase_section
#print axioms Kasumi.Impact.Film.erase_exterior
#print axioms Kasumi.Impact.Film.initial_eq
#print axioms Kasumi.Impact.Film.terminal_eq
#print axioms Kasumi.Impact.Film.exposed_eq
