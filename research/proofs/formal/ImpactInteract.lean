import ImpactSlabs

/-! Time traces match before testing. This rules out a missing point
mass at either interaction, for every conserved component and for heat. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S) (j : Channel)

theorem liquid_slice (S : Stack) (b i : Bool) (φ : Scalar) :
    (sheet d b i (returnFlow S)).sectionAt j φ S.arrive =
      slice S.arrive (S.water.v*S.arrive) S.depth
        (test φ (j.flow (wet d S.water.post S.water.v b i))) := by
  rw [returnFlow]
  split <;> simp only [sheet,aligned,reverseLine,Row.sectionAt,Row.volume,path_start,
    path_pos,zero_add,sub_zero,sub_self,mul_zero,add_zero,slice_zero]

theorem first_slice (b i : Bool) (φ : Scalar) :
    (sheet d b i (waiting w)).sectionAt j φ 0 =
      (sheet d b i (crossing w)).sectionAt j φ 0 := by
  have h := w.gas_at_zero j φ
  unfold Row.sectionAt at h
  simp only [waiting,crossing,travel,initialGas,support,sheet,Row.sectionAt,Row.volume,
    path_start,still_pos,h,slice_zero,zero_add,add_zero,add_assoc]

theorem second_slice (b i : Bool) (φ : Scalar) :
    (sheet d b i (crossing w)).sectionAt j φ S.arrive =
      (sheet d b i (coupled w)).sectionAt j φ S.arrive := by
  have h := liquid_slice d j S b i φ
  unfold Row.sectionAt at h
  simp only [crossing,coupled,moving,travel,support,sheet,aligned,Row.sectionAt,
    Row.volume,h,still_pos,path_start,path_pos,zero_add,sub_zero,S.timing,sub_self,mul_zero,
    add_zero,slice_zero]

variable (φ : Bool → Scalar)

theorem first_time :
    sectionAt d j φ (waiting w) 0 = sectionAt d j φ (crossing w) 0 :=
  congrArg four (funext fun b => funext fun i => first_slice d w j b i (φ b))

theorem second_time :
    sectionAt d j φ (crossing w) S.arrive = sectionAt d j φ (coupled w) S.arrive :=
  congrArg four (funext fun b => funext fun i => second_slice d w j b i (φ b))

def timeline (F : ℝ → ℝ → Ribbon → ℝ) :=
  F w.start 0 (waiting w) + F 0 S.arrive (crossing w) + F S.arrive w.finish (coupled w)

def integral := timeline w (fun a e => weak d a e j φ)
def boundary := timeline w (fun a e => outside d a e j φ)
def reversibleWork := timeline w (fun a e => compression d a e φ)
def releases := timeline w (fun a e => generated d a e φ)

theorem interaction (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    integral d w j φ + j.weight * (reversibleWork d w φ + releases d w φ) =
      sectionAt d j φ (coupled w) w.finish - sectionAt d j φ (waiting w) w.start +
        boundary d w j φ := by
  have p := section_balance j (waiting_valid d w) w.early hp hc
  have q := section_balance j (crossing_valid d w) S.time_pos hp hc
  have r := section_balance j (coupled_valid d w h hn) w.late hp hc
  rw [first_time] at p
  rw [second_time] at q
  unfold integral reversibleWork releases boundary timeline
  linear_combination p + q + r

theorem weak_conserved (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hj : j ≠ .caloric) :
    integral d w j φ =
      sectionAt d j φ (coupled w) w.finish - sectionAt d j φ (waiting w) w.start +
        boundary d w j φ := by
  have hz : j.weight = 0 := by cases j <;> first | rfl | contradiction
  simpa only [hz,zero_mul,add_zero] using interaction d w j φ h hn hp hc

def ones : Bool → Scalar := fun _ => 1

theorem budget (h : S.Oriented) (hn : Nonexpanding S) :
    sectionAt d .caloric ones (coupled w) w.finish -
      sectionAt d .caloric ones (waiting w) w.start + boundary d w .caloric ones -
      reversibleWork d w ones = releases d w ones := by
  have m := interaction d w .caloric ones h hn (fun _ => contDiff_const) (fun _ => rfl)
  have hz : integral d w .caloric ones = 0 := by
    simp [integral,timeline,weak,four,both,ones,Row.constant]
  rw [hz,zero_add,Channel.weight,one_mul] at m
  linear_combination -m

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.liquid_slice
#print axioms Kasumi.Impact.Film.first_slice
#print axioms Kasumi.Impact.Film.second_slice
#print axioms Kasumi.Impact.Film.first_time
#print axioms Kasumi.Impact.Film.second_time
#print axioms Kasumi.Impact.Film.interaction
#print axioms Kasumi.Impact.Film.weak_conserved
#print axioms Kasumi.Impact.Film.budget
