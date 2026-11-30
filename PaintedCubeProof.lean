import SourceBridge
import OriginalStack
import VisibleEnds
import PhysicalResult

/-!
# Counting painted (6 × 6 × 6) cube assemblies

The five-class stock of the original 36 bricks and exact global coverage
are specified by `ValidAssembly` in `SourceCoords`. The original arrangement's
stock is checked separately by `initial_stock_computed` in `OriginalStack`.
-/
namespace OMA.S_mo_311875

theorem main : Nat.card {T : Finset Brick // ValidAssembly T} = 30759257448 :=
  valid_card_eq.trans PaintedCube.LocalConfigurations.geometric_count

/-- The same count expressed directly in terms of the visible 1 × 2 ends. -/
theorem visible_pattern_count : Nat.card realisableEndPatterns = 30759257448 :=
  (Nat.card_congr endPatternEquiv).symm.trans main

#print axioms main
#print axioms visible_pattern_count

end OMA.S_mo_311875
