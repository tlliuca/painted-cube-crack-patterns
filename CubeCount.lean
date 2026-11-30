import DenseStage
import PaintedNumeric

namespace PaintedCube.Indexed
open scoped BigOperators

private theorem certificates : TableCertificates where
  valid := by
    intro o ho
    have h := local_bounds o ho
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  profileRows z p hp := profile_invariant z.val z.isLt p hp
  dominoRows := domino_invariant

/-- An assignment chooses one of the 378 local tilings at every geometric
octant of the cube. Each assignment is counted once exactly when all twelve
seams agree and its two independent inventories have the required totals. -/
theorem coordinate_count :
    ((Finset.univ : Finset (Contraction.Sides → Choice)).filter fun a =>
      Contraction.worldSeams labels a ∧ (∑ s : Contraction.Sides, short (a s)) = 24 ∧
        (∑ s : Contraction.Sides, Contraction.handAt hand a s) = 4).card =
    patternCount := by
  have hs (i : Choice) : 2 ≤ short i :=
    (local_bounds (choice i) (List.get_mem _ _)).2.2.2.1
  have hh (i : Choice) : hand i ≤ 1 :=
    (local_bounds (choice i) (List.get_mem _ _)).2.2.2.2.2
  have bound : Fintype.card Choice ^ 8 < 2 ^ 70 := by
    rw [Fintype.card_fin,octants_length]
    decide
  rw [Contraction.painted_count_by_digits labels short hand hs hh bound,
    total_eq_contraction certificates]
  rfl

theorem coordinate_count_value :
    ((Finset.univ : Finset (Contraction.Sides → Choice)).filter fun a =>
      Contraction.worldSeams labels a ∧ (∑ s : Contraction.Sides, short (a s)) = 24 ∧
        (∑ s : Contraction.Sides, Contraction.handAt hand a s) = 4).card =
    30759257448 := coordinate_count.trans patternCount_eq

#print axioms coordinate_count_value
end PaintedCube.Indexed
