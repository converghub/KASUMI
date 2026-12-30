import ImpactReleasePair

/-! A two-collision weak law when the solid reflects a release.
Internally joined axial faces never enter the exterior integral. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S) (j : Channel) (φ : Bool → Scalar)

def early (F : ℝ → ℝ → Ribbon → ℝ) :=
  F w.start 0 (waiting w) + F 0 S.arrive (crossing w)

def throughout (F : ℝ → ℝ → Ribbon → ℝ) :=
  early w F + (F S.arrive w.finish (upstream w) + F S.arrive w.finish (downstream w))

def integral := early w (fun a e => weak d a e j φ) +
  four fun b i => (after d w b i).weak S.arrive w.finish j (φ b)

def boundary := early w (fun a e => outside d a e j φ) +
  four fun b i => exterior S.arrive w.finish j (φ b) b (after d w b i)

def reversibleWork := throughout w (fun a e => compression d a e φ) +
  four fun b i => (cell d S b i).reversible S.arrive w.finish (φ b)

def releases := throughout w (fun a e => generated d a e φ) + middleDrag d w φ

def terminal (t : ℝ) := four fun b i => (after d w b i).sectionAt j (φ b) t

theorem transition :
    sectionAt d j φ (crossing w) S.arrive = terminal d w j φ S.arrive :=
  congrArg four (funext fun b => funext fun i => continuous_time d w b i j (φ b))

theorem four_add (f g k : Bool → Bool → ℝ) :
    (four fun b i => f b i + g b i + k b i) = four f + four g + four k := by
  simp only [four,both]
  ring

theorem terminal_split (t : ℝ) :
    terminal d w j φ t = sectionAt d j φ (upstream w) t +
      (four fun b i => (cell d S b i).sectionAt j (φ b) t) + sectionAt d j φ (downstream w) t :=
  four_add (fun b i => (sheet d b i (upstream w)).sectionAt j (φ b) t)
    (fun b i => (cell d S b i).sectionAt j (φ b) t)
    (fun b i => (sheet d b i (downstream w)).sectionAt j (φ b) t)

theorem integral_split :
    integral d w j φ = throughout w (fun a e => weak d a e j φ) +
      four fun b i => (cell d S b i).weak S.arrive w.finish j (φ b) := by
  have h := four_add
    (fun b i => (sheet d b i (upstream w)).weak S.arrive w.finish j (φ b))
    (fun b i => (cell d S b i).weak S.arrive w.finish j (φ b))
    (fun b i => (sheet d b i (downstream w)).weak S.arrive w.finish j (φ b))
  simp only [integral,throughout,weak,after,Row.weak,Row.volume] at h ⊢
  linear_combination h

theorem boundary_split (hn : Expanding S) :
    boundary d w j φ = throughout w (fun a e => outside d a e j φ) +
      four fun b i => exterior S.arrive w.finish j (φ b) b (cell d S b i) := by
  simp only [boundary,exterior_split j _ _ d w hn,throughout,outside,four,both]
  ring

theorem interaction (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    integral d w j φ + j.weight * (reversibleWork d w φ + releases d w φ) =
      terminal d w j φ w.finish - sectionAt d j φ (waiting w) w.start +
        boundary d w j φ := by
  have p := section_balance j (waiting_valid d w) w.early hp hc
  have q := section_balance j (crossing_valid d w) S.time_pos hp hc
  have u := section_balance j (before_valid d w hn) w.late hp hc
  have m := cell_balance d j w φ hn hp hc
  have v := section_balance j (ahead_valid d w h) w.late hp hc
  rw [first_time] at p
  rw [transition,terminal_split] at q
  rw [integral_split,boundary_split d w j φ hn,terminal_split]
  unfold reversibleWork releases throughout early
  linear_combination p + q + u + m + v

theorem budget (h : S.Oriented) (hn : Expanding S) :
    terminal d w .caloric ones w.finish - sectionAt d .caloric ones (waiting w) w.start +
      boundary d w .caloric ones - reversibleWork d w ones = releases d w ones := by
  have he := interaction d w .caloric ones h hn (fun _ => contDiff_const) (fun _ => rfl)
  have hi : integral d w .caloric ones = 0 := by
    simp [integral,early,ones,weak,four,both,Row.constant]
  rw [hi,zero_add,Channel.weight,one_mul] at he
  linear_combination -he

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.transition
#print axioms Kasumi.Impact.Film.Release.four_add
#print axioms Kasumi.Impact.Film.Release.terminal_split
#print axioms Kasumi.Impact.Film.Release.integral_split
#print axioms Kasumi.Impact.Film.Release.boundary_split
#print axioms Kasumi.Impact.Film.Release.interaction
#print axioms Kasumi.Impact.Film.Release.budget
