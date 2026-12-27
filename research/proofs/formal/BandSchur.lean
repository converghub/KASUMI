import BandDefect

/-! A square correction system on precisely the original interface space.
The reference pressure has the chosen scaled mean for every interface iterate. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}

def schur (L : V →ₗ[ℝ] V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) : W →ₗ[ℝ] W :=
  LinearMap.id + T.comp (L.comp D)

def state (L : V →ₗ[ℝ] V) (D : W →ₗ[ℝ] V) (f : V) (y : W) := L (f-D y)

theorem equation (L : V →ₗ[ℝ] V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (f : V) (y : W) :
    T (state L D f y) - y = T (L f) - schur L D T y := by
  simp only [state,schur,map_sub,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply]
  abel

theorem shape_zero (hb : Base A L m z) (D : W →ₗ[ℝ] V) (f : V) (y : W) :
    project m z (A (state L D f y) - (f-D y))=0 := by
  rw [map_sub,state,hb _,sub_self]

theorem every_step (hs : Split S C A D T) (ht : TotalLaw m S C σ η)
    (hb : Base A L m z) (hc : ∀ v, η (L v)=0)
    {b e : V} {c : ℝ} (h0 : m (load S b e c)=0) (y : W) :
    residual S C b e c (state L D (load S b e c) y) =
      project m z (D (T (L (load S b e c))-schur L D T y)) := by
  have hm := centered_residual ht h0 (hc (load S b e c-D y))
  rw [ledger hs b e z m c _ y,shape_zero hb,equation,zero_add,state,hm,zero_div,zero_smul,add_zero]

theorem solve (hs : Split S C A D T) (ht : TotalLaw m S C σ η)
    (hb : Base A L m z) (hc : ∀ v, η (L v)=0)
    {b e : V} {c : ℝ} (h0 : m (load S b e c)=0)
    {y : W} (hy : schur L D T y = T (L (load S b e c))) :
    S (C (state L D (load S b e c) y)+c•e) = b := by
  apply sub_eq_zero.mp
  change residual S C b e c _ = 0
  rw [every_step hs ht hb hc h0,hy,sub_self,map_zero,map_zero]

theorem exact_base_error (hs : Split S C A D T) (ht : TotalLaw m S C σ η)
    (hb : Base A L m z) (hc : ∀ v, η (L v)=0)
    {f : V} (hf : m f=0) (y : W) :
    S (C (state L D f y)) - f = project m z (D (T (state L D f y)-y)) := by
  rw [equation]
  simpa only [residual,load,zero_smul,add_zero,sub_zero] using
    every_step hs ht hb hc (zero_shift S hf 0) y

theorem injective (hs : Split S C A D T) (ht : TotalLaw m S C σ η)
    (hb : Base A L m z) (hc : ∀ v, η (L v)=0)
    (hu : ∀ v, η v=0 → S (C v)=0 → v=0) :
    Function.Injective (schur L D T) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have hp := exact_base_error hs ht hb hc (map_zero m) y
  rw [equation,map_zero,map_zero,hy,sub_self,map_zero,map_zero,sub_zero] at hp
  have hv : state L D 0 y = 0 := hu (state L D 0 y) (hc _) hp
  have h := equation L D T 0 y
  simpa only [hv,map_zero,hy,sub_self,zero_sub,neg_eq_zero] using h

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.equation
#print axioms Kasumi.BandGauge.shape_zero
#print axioms Kasumi.BandGauge.every_step
#print axioms Kasumi.BandGauge.solve
#print axioms Kasumi.BandGauge.exact_base_error
#print axioms Kasumi.BandGauge.injective
