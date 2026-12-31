import grid_integer_model

namespace Kasumi.Grid.Integer.Model

noncomputable section
variable {I R : Type} (m : Model I R) (a : Input I)

theorem midpoint_v :
    midpoint (m.old a).2 (m.next a).2 = m.midV a := by
  funext i
  dsimp [old,next,midV,scaled,midpoint,Input.nextV]
  push_cast
  ring

theorem midpoint_d :
    midpoint (m.old a).1 (m.next a).1 = scaled (2*m.S*m.T) a.centerD := by
  funext i
  dsimp [old,next,scaled,midpoint,Input.centerD]
  push_cast
  ring

theorem change_v :
    (m.next a).2 - (m.old a).2 = m.change a := by
  funext i
  simp only [old,next,scaled,change,Pi.sub_apply,Input.delta,Input.nextV]
  push_cast
  ring

theorem kinematic : Kinematic m.h (m.old a) (m.next a) := by
  intro i
  rw [m.midpoint_v]
  simp only [old,next,scaled,midV,h,Pi.add_apply]
  push_cast
  ring

theorem scaled_mid :
    m.h • m.midV a = scaled (m.S*m.T) a.W := by
  funext i
  simp only [midV,scaled,h,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

variable [Fintype I] [Fintype R]

omit [Fintype R] in
theorem row_scaled (d : ℤ) (v : Vector I) (j : R) :
    m.mesh.row (scaled d v) j = (m.row v j:ℝ)/d := by
  dsimp only [Mesh.row,mesh,row,scaled]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype I] in
theorem adj_scaled (d : ℤ) (v : Vector R) :
    m.mesh.adj (scaled d v) = scaled d (m.adj v) := by
  funext i
  dsimp only [Mesh.adj,mesh,adj,scaled]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem load_zero :
    m.mesh.load (midpoint (m.old a).1 (m.next a).1)
      (midpoint (m.old a).2 (m.next a).2) =
    scaled m.loadScale (m.adj (m.line0 a)) := by
  rw [m.midpoint_d,m.midpoint_v,Mesh.load,← m.adj_scaled]
  apply congrArg m.mesh.adj
  funext j
  rw [m.row_scaled,midV,m.row_scaled]
  simp only [mesh,scaled,line0,loadScale]
  push_cast
  ring

theorem load_one :
    m.mesh.load (m.h • m.midV a) (m.change a) =
    scaled m.loadScale (m.adj (m.line1 a)) := by
  rw [m.scaled_mid,Mesh.load,← m.adj_scaled]
  apply congrArg m.mesh.adj
  funext j
  rw [m.row_scaled,change,m.row_scaled]
  simp only [mesh,scaled,line1,loadScale]
  push_cast
  ring

theorem load_two :
    m.mesh.load (m.change a) 0 = scaled (m.C*m.S*m.L) (m.R2 a) := by
  rw [Mesh.load,R2,← m.adj_scaled]
  apply congrArg m.mesh.adj
  funext j
  have h0 : m.mesh.row 0 j = 0 := by simp [Mesh.row]
  rw [change,m.row_scaled,h0]
  simp only [mesh,scaled,line2]
  push_cast
  ring

end
end Kasumi.Grid.Integer.Model

#print axioms Kasumi.Grid.Integer.Model.midpoint_v
#print axioms Kasumi.Grid.Integer.Model.midpoint_d
#print axioms Kasumi.Grid.Integer.Model.change_v
#print axioms Kasumi.Grid.Integer.Model.kinematic
#print axioms Kasumi.Grid.Integer.Model.scaled_mid
#print axioms Kasumi.Grid.Integer.Model.row_scaled
#print axioms Kasumi.Grid.Integer.Model.adj_scaled
#print axioms Kasumi.Grid.Integer.Model.load_zero
#print axioms Kasumi.Grid.Integer.Model.load_one
#print axioms Kasumi.Grid.Integer.Model.load_two
