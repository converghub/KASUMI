import ImpactStorageFan

/-! The masses in the liquid and the plate stay fixed. For each
constituent on each strip, compression changes specific energy only
on the mass crossed by the corresponding front. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable (d : Setup) (b i : Bool)

theorem slice_wet (t l r : ℝ) (a : Fluid) (u : ℝ) :
    slice t l r (test 1 (Channel.caloric.flow (wet d a u b i))) =
      (r-l) * (a.ρ * internal a) :=
  slice_uniform t l r _ _ (fun _ _ => rfl)

theorem slice_plate (t l r : ℝ) (a : Solid.Material) (u : ℝ) :
    slice t l r (test 1 (Channel.caloric.flow (plate d a u b))) =
      (r-l) * (a.ρ / Solid.stretchRatio a u *
        (Solid.caloric a (Solid.stretchRatio a u) + rising d t)) :=
  slice_uniform t l r _ _ (fun _ h => by rw [←h]; rfl)

variable (S : Stack)

theorem front_storage :
    waterMass S * internal S.water.post =
      waterMass S * internal S.liquid + S.arrive * S.liquid.input S.water.d := by
  have hz : waterMass S = S.arrive * S.liquid.Z S.water.d := by
    rw [←S.liquid.rho_s,waterMass]
    change S.liquid.ρ * S.depth = S.arrive * (S.liquid.ρ * S.water.s)
    linear_combination -S.liquid.ρ * S.timing
  have he : internal S.water.post =
      internal S.liquid + S.liquid.input S.water.d / S.liquid.Z S.water.d :=
    energy_rise S.liquid S.water.strong.le
  rw [he,mul_add,hz,mul_assoc S.arrive _ (_ / _),
    mul_div_cancel₀ _ (S.liquid.Z_pos S.water.strong.le).ne']

theorem reverse_storage (hn : Nonexpanding S) :
    (S.water.out S.load).ρ * (S.speed - S.water.rear S.load) *
      (internal (S.water.out S.load) - internal S.water.post) =
      S.water.post.input (S.water.rise S.load) := by
  rw [reverse_mass S hn,Incident.rear,sub_sub_cancel,S.water.post.rho_s,
    Incident.rise,max_eq_right hn,Incident.out,dif_neg (not_lt.mpr hn),
    energy_rise,add_sub_cancel_left,mul_div_cancel₀ _ (S.water.post.Z_pos hn).ne']

theorem return_storage (hn : Nonexpanding S) (t : ℝ) :
    (sheet d b i (returnFlow S)).sectionAt .caloric 1 t =
      waterMass S * internal S.water.post +
        (t-S.arrive) * S.water.post.input (S.water.rise S.load) := by
  rw [returnFlow]
  split
  · rename_i h
    have hz := reverse_storage S hn
    rw [unchanged S h,sub_self,mul_zero] at hz
    simp only [sheet,Row.sectionAt,Row.volume,slice_wet,←hz,mul_zero,add_zero]
    have hm := match_balance S h t
    unfold width at hm
    linear_combination internal S.water.post * hm
  have hm := return_balance S hn t
  simp only [sheet,Row.sectionAt,Row.volume,slice_wet,width,aligned,reverseLine,path_pos,
    zero_add,sub_zero] at hm ⊢
  linear_combination internal S.water.post * hm + (t-S.arrive) * reverse_storage S hn

variable {S} (w : Window S)

theorem support_storage (t : ℝ) :
    (sheet d b i (support w)).sectionAt .caloric 1 t =
      steelMass w * (S.solid.e + rising d t) := by
  simp only [support,sheet,Row.sectionAt,Row.volume,still_pos,slice_plate,steelMass,
    Solid.stretchRatio,Solid.caloric,zero_div,sub_zero,sub_self,mul_zero,add_zero,div_one]
  ring

theorem moving_storage (h : S.Oriented) (t : ℝ) :
    (sheet d b i (moving w)).sectionAt .caloric 1 t =
      steelMass w * (S.solid.e + rising d t) +
        (t-S.arrive) * (S.solid.p * S.speed) := by
  have hm := plate_balance w h t
  have he : (S.solid.c - S.speed) * (S.solid.ρ / Solid.stretchRatio S.solid S.speed) *
      (Solid.caloric S.solid (Solid.stretchRatio S.solid S.speed) - S.solid.e) =
      S.solid.p * S.speed := Solid.thermal_work S.solid h 0
  have hz : Solid.caloric S.solid (Solid.stretchRatio S.solid 0) = S.solid.e := by
    simp [Solid.caloric,Solid.stretchRatio]
  simp only [moving,sheet,Row.sectionAt,Row.volume,slice_plate,width,aligned,path_pos,hz] at hm ⊢
  linear_combination (S.solid.e + rising d t) * hm + (t-S.arrive) * he

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.slice_wet
#print axioms Kasumi.Impact.Film.slice_plate
#print axioms Kasumi.Impact.Film.front_storage
#print axioms Kasumi.Impact.Film.reverse_storage
#print axioms Kasumi.Impact.Film.return_storage
#print axioms Kasumi.Impact.Film.support_storage
#print axioms Kasumi.Impact.Film.moving_storage
