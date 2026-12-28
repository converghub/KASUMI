import ConeFlux

/-! Undoing the closed-grid incidence operator at a cell. Arrays use
face indices from zero to n, with zero exterior values. Self-loops in
the original representation cancel, whatever their assigned values. -/
noncomputable section
namespace Kasumi.Grid.Periodic

variable {n m : ℕ}

def hor (f : Face n n → ℝ) (a x : ℕ) : ℝ :=
  if h : a < n ∧ 0 < x ∧ x < n then f (.inl (⟨a,h.1⟩,⟨x-1,by omega⟩)) else 0

def ver (f : Face n n → ℝ) (y b : ℕ) : ℝ :=
  if h : b < n ∧ 0 < y ∧ y < n then f (.inr (⟨y-1,by omega⟩,⟨b,h.1⟩)) else 0

theorem hor_bound {f : Face n n → ℝ} (hf : Fits (unitGrid n n) f) (a x : ℕ) :
    |hor f a x| ≤ 1 := by
  unfold hor
  split
  · exact hf _
  · simp

theorem ver_bound {f : Face n n → ℝ} (hf : Fits (unitGrid n n) f) (y b : ℕ) :
    |ver f y b| ≤ 1 := by
  unfold ver
  split
  · exact hf _
  · simp

private theorem same_div (f : Face n n → ℝ) (i : Cell n n) :
    div (unitGrid n n) f i = div (unitGrid n n) (Cone.field (hor f) (ver f)) i := by
  apply Finset.sum_congr rfl
  rintro (⟨a,b⟩ | ⟨a,b⟩) _
  · by_cases h : b.val + 1 < n
    · have he : Cone.field (hor f) (ver f) (.inl (a,b)) = f (.inl (a,b)) := by
        simp [Cone.field,hor,h]
      rw [he]
    · simp [unitGrid,mesh,next,h]
  · by_cases h : a.val + 1 < n
    · have he : Cone.field (hor f) (ver f) (.inr (a,b)) = f (.inr (a,b)) := by
        simp [Cone.field,ver,h]
      rw [he]
    · simp [unitGrid,mesh,next,h]

theorem stencil (f : Face n n → ℝ) (i : Cell n n) :
    div (unitGrid n n) f i =
      hor f i.1.val (i.2.val+1) - hor f i.1.val i.2.val +
      (ver f (i.1.val+1) i.2.val - ver f i.1.val i.2.val) := by
  rw [same_div,Cone.field_div _ _ (by simp [hor]) (by simp [ver])]

def site (i : HalfSite m) : Cell (2*m) (2*m) := (i.1,⟨i.2.val,by omega⟩)

theorem site_sum (r : Cell (2*m) (2*m) → ℝ) :
    (∑ i, r (site i)) = total (slab (2*m) (2*m) m) r := by
  refine Finset.sum_bij (fun i _ => site i) (fun i _ => mem_slab.mpr i.2.isLt) ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ heq
    simpa only [site,Prod.mk.injEq,Fin.ext_iff] using heq
  · rintro ⟨a,b⟩ h
    exact ⟨(a,⟨b.val,mem_slab.mp h⟩),Finset.mem_univ _,rfl⟩

def prev (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩
  invFun i := ⟨if i.val+1 < n then i.val+1 else 0,by split <;> omega⟩
  left_inv i := by apply Fin.ext; simp only; split_ifs <;> omega
  right_inv i := by apply Fin.ext; simp only; split_ifs <;> first | contradiction | omega

theorem previous {g : ℕ → ℝ} (hg : g n = g 0) (i : Fin n) :
    g ((prev n i).val+1) = g i.val := by
  change g ((if i.val = 0 then n-1 else i.val-1)+1) = _
  split
  · rename_i h
    rw [h,show n-1+1 = n by omega,hg]
  · rw [show i.val-1+1 = i.val by omega]

def left (m : ℕ) : Equiv.Perm (HalfSite m) :=
  Equiv.prodCongr (Equiv.refl _) (prev m)

def up (m : ℕ) : Equiv.Perm (HalfSite m) :=
  Equiv.prodCongr (prev (2*m)) (Equiv.refl _)

theorem left_up (m : ℕ) :
    Function.Commute (left m : HalfSite m → HalfSite m) (up m : HalfSite m → HalfSite m) :=
  fun _ => rfl

end Kasumi.Grid.Periodic
#print axioms Kasumi.Grid.Periodic.stencil
#print axioms Kasumi.Grid.Periodic.site_sum
