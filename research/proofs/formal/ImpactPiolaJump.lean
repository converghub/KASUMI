import ImpactPiolaBulk
import ImpactLayer

/-! Normal fluxes for moving surfaces, without a choice of coordinates
or a unit-length assumption. At nonzero mass flux a rank-one relation
also enforces the normal constraint. The material case is separate. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled PhaseAffine Finset

def normalFlux (C : Current) (n : Vec) (D : ℝ) (z : X) :=
  (∑ j : Axis, n j * C j.succ z) - D * C 0 z

theorem axial_flux (C : Current) (D : ℝ) (z : X) :
    normalFlux C axis D z = through C D z := by
  rw [normalFlux,show (∑ j : Axis, axis j * C j.succ z) = C 1 z from
    axis_val (fun j => C j.succ z)]
  rfl

theorem graph_flux (C : Current) {k : Slot} (hk : k ≠ 0) (g : Scalar) (z : X) :
    Chart.pull k g C k z =
      normalFlux C (Chart.normal k g z) (dx 0 g z) (Chart.warp k g z) :=
  Chart.face_rate hk g z C

variable (B : Body) (n : Vec) (D : ℝ) (z : X)

theorem mass_normal :
    normalFlux (mass B) n D z = B.ρ z * (dot n (B.v z) - D) := by
  simp only [normalFlux,mass,Fin.cases_succ,Fin.cases_zero,mul_one,dot,mul_sub,mul_sum]
  simp only [Fin.sum_univ_three]
  ring

theorem column_normal (A : Axis) :
    normalFlux (column B A) n D z = B.ρ z * dot n (fun j => B.F z j A) := by
  rw [normalFlux,column_time,mul_zero,sub_zero,dot,mul_sum]
  exact sum_congr rfl fun j _ => by rw [column_space]; ring

theorem evolution_normal (i A : Axis) :
    normalFlux (evolution B i A) n D z =
      normalFlux (mass B) n D z * B.F z i A - normalFlux (column B A) n D z * B.v z i := by
  simp only [normalFlux,evolution,mul_sub,sub_mul,mul_assoc,sum_sub_distrib,sum_mul]
  ring

theorem evolution_through (i A : Axis) :
    through (evolution B i A) D z =
      through (mass B) D z * B.F z i A - through (column B A) D z * B.v z i := by
  simp only [←axial_flux,evolution_normal]

theorem column_through (A : Axis) :
    through (column B A) D z = B.ρ z * B.F z 0 A := by
  rw [←axial_flux,column_normal,axis_val]

theorem material_flux (hv : dot n (B.v z) = D) (i A : Axis) :
    normalFlux (evolution B i A) n D z =
      -(B.ρ z * dot n (fun j => B.F z j A)) * B.v z i := by
  rw [evolution_normal,mass_normal,column_normal,hv,sub_self,mul_zero,zero_mul,zero_sub,neg_mul]

/-- The sign is for the normal pointing from the liquid into the solid.
A zero extension on the liquid side has exactly this distributional source. -/
theorem contact_flux {f : Contact.Face} (law : Contact.Law f) (hr : Seam.state B z = f.R)
    (i A : Axis) :
    normalFlux (evolution B i A) f.n (dot f.n f.w) z =
      -normalFlux (column B A) f.n (dot f.n f.w) z * B.v z i := by
  have hv : B.v z = f.R.v := congrArg Contact.Trace.v hr
  rw [material_flux B _ _ _ (by rw [hv,law.right]),column_normal]

def Jump (L R : Body) (n : Vec) (D : ℝ) (z : X) (A : Axis) :=
  normalFlux (column L A) n D z = normalFlux (column R A) n D z ∧
  ∀ i, normalFlux (evolution L i A) n D z = normalFlux (evolution R i A) n D z

def RankOne (L R : Body) (n : Vec) (D : ℝ) (z : X) (A : Axis) :=
  ∀ i, normalFlux (mass L) n D z * (R.F z i A - L.F z i A) =
    normalFlux (column L A) n D z * (R.v z i - L.v z i)

variable {n D z} {L R : Body} {A : Axis}

theorem jump_iff (hm : normalFlux (mass L) n D z = normalFlux (mass R) n D z) :
    Jump L R n D z A ↔
      normalFlux (column L A) n D z = normalFlux (column R A) n D z ∧ RankOne L R n D z A := by
  refine and_congr_right fun hc => ?_
  simp only [RankOne,evolution_normal,←hm,←hc]
  exact forall_congr' fun i => by constructor <;> intro h <;> linear_combination -h

theorem normal_from_rank (hm : normalFlux (mass L) n D z = normalFlux (mass R) n D z)
    (hn : normalFlux (mass L) n D z ≠ 0) (hk : RankOne L R n D z A) :
    normalFlux (column L A) n D z = normalFlux (column R A) n D z := by
  let m := normalFlux (mass L) n D z
  let p := normalFlux (column L A) n D z
  have hsum :
      m * (dot n (fun j => R.F z j A) - dot n (fun j => L.F z j A)) =
        p * (dot n (R.v z) - dot n (L.v z)) := by
    simp only [dot,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change m * _ = p * _
    have h : m * (R.F z j A - L.F z j A) = p * (R.v z j - L.v z j) := hk j
    linear_combination n j * h
  have hl : m * dot n (fun j => L.F z j A) = p * (dot n (L.v z) - D) := by
    unfold m p
    rw [mass_normal,column_normal]
    ring
  have hr : m * dot n (fun j => R.F z j A) = p * (dot n (R.v z) - D) := by
    linear_combination hsum + hl
  have he : m = R.ρ z * (dot n (R.v z) - D) := hm.trans (mass_normal R n D z)
  apply mul_left_cancel₀ hn
  change m * p = m * normalFlux (column R A) n D z
  rw [column_normal]
  linear_combination p * he - R.ρ z * hr

theorem crossing_iff (hm : normalFlux (mass L) n D z = normalFlux (mass R) n D z)
    (hn : normalFlux (mass L) n D z ≠ 0) :
    Jump L R n D z A ↔ RankOne L R n D z A := by
  rw [jump_iff hm]
  exact ⟨And.right,fun h => ⟨normal_from_rank hm hn h,h⟩⟩

theorem material_iff (hl : dot n (L.v z) = D) (hr : dot n (R.v z) = D) :
    Jump L R n D z A ↔
      normalFlux (column L A) n D z = normalFlux (column R A) n D z ∧
      (normalFlux (column L A) n D z = 0 ∨ R.v z = L.v z) := by
  have hm : normalFlux (mass L) n D z = normalFlux (mass R) n D z := by
    rw [mass_normal,mass_normal,hl,hr,sub_self,mul_zero,mul_zero]
  rw [jump_iff hm]
  refine and_congr_right fun _ => ?_
  simp only [RankOne,mass_normal,hl,sub_self,mul_zero,zero_mul]
  constructor
  · intro h
    by_cases he : normalFlux (column L A) n D z = 0
    · exact .inl he
    exact .inr (funext fun i => sub_eq_zero.mp ((mul_eq_zero.mp (h i).symm).resolve_left he))
  rintro (h|h) i <;> simp [h]

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.axial_flux
#print axioms Kasumi.Impact.Piola.graph_flux
#print axioms Kasumi.Impact.Piola.mass_normal
#print axioms Kasumi.Impact.Piola.column_normal
#print axioms Kasumi.Impact.Piola.evolution_normal
#print axioms Kasumi.Impact.Piola.evolution_through
#print axioms Kasumi.Impact.Piola.column_through
#print axioms Kasumi.Impact.Piola.material_flux
#print axioms Kasumi.Impact.Piola.contact_flux
#print axioms Kasumi.Impact.Piola.jump_iff
#print axioms Kasumi.Impact.Piola.normal_from_rank
#print axioms Kasumi.Impact.Piola.crossing_iff
#print axioms Kasumi.Impact.Piola.material_iff
