import PortGeometry
import ArithmeticRow
import CubeCount

namespace PaintedCube.LocalConfigurations
open CubeGeometry

def serialize : (Side → Fin 378) ≃ (Contraction.Sides → Indexed.Choice) where
  toFun a s := rowIndex (a s)
  invFun a s := rowIndex.symm (a s)
  left_inv a := funext fun s => rowIndex.symm_apply_apply (a s)
  right_inv a := funext fun s => rowIndex.apply_symm_apply (a s)

private theorem axes_match (i : Fin 378) :
    label i 0 = Indexed.labels.x (rowIndex i) ∧
    label i 1 = Indexed.labels.y (rowIndex i) ∧ label i 2 = Indexed.labels.z (rowIndex i) := by
  let o := octants.get (rowIndex i)
  have ho := local_bounds o (List.get_mem _ _)
  have eq := arithmetic_row i
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩
  · change (features (localRow i)).x = o.x % 15
    rw [Nat.mod_eq_of_lt ho.1]
    exact congrArg Features.x eq
  · change (features (localRow i)).y = o.y % 15
    rw [Nat.mod_eq_of_lt ho.2.1]
    exact congrArg Features.y eq
  · change (features (localRow i)).z = o.z % 15
    rw [Nat.mod_eq_of_lt ho.2.2.1]
    exact congrArg Features.z eq

def accepted (a : Contraction.Sides → Indexed.Choice) : Prop :=
  Contraction.worldSeams Indexed.labels a ∧
  (∑ s : Contraction.Sides, Indexed.short (a s)) = 24 ∧
  (∑ s : Contraction.Sides, Contraction.handAt Indexed.hand a s) = 4

theorem accepted_iff (a : Side → Fin 378) :
    Seams a ∧ Scores a ↔ accepted (serialize a) := by
  have x (i : Fin 378) := (axes_match i).1
  have y (i : Fin 378) := (axes_match i).2.1
  have z (i : Fin 378) := (axes_match i).2.2
  have s (i : Fin 378) : (features (localRow i)).short = Indexed.short (rowIndex i) :=
    congrArg Features.short (arithmetic_row i)
  have h (i : Fin 378) : (features (localRow i)).hand = Indexed.hand (rowIndex i) :=
    congrArg Features.hand (arithmetic_row i)
  simp only [Seams,Scores,accepted,Contraction.worldSeams,Contraction.handAt,x,y,z,s,h]
  rfl

noncomputable def legalAssignments :
    {a : Side → Fin 378 // Seams a ∧ Scores a} ≃ {a // accepted a} where
  toFun v := ⟨serialize v.val,(accepted_iff _).mp v.property⟩
  invFun v := ⟨serialize.symm v.val,(accepted_iff _).mpr (by simpa using v.property)⟩
  left_inv v := Subtype.ext (serialize.symm_apply_apply v.val)
  right_inv v := Subtype.ext (serialize.apply_symm_apply v.val)

theorem geometric_count : Nat.card {P // GlobalCover P ∧ GlobalInventory P} = 30759257448 := by
  classical
  rw [global_card,Nat.card_congr legalAssignments,Nat.card_eq_fintype_card]
  apply Eq.trans _ Indexed.coordinate_count_value
  apply Fintype.card_of_subtype
  intro a
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ a)

#print axioms geometric_count
end PaintedCube.LocalConfigurations
