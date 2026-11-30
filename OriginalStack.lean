import SourceCoords

namespace OMA.S_mo_311875

/-- Length three runs across, length two runs back, and unit thickness runs up. -/
def initialStack : Finset Brick :=
  Finset.univ.filter (fun p : Brick => p.1 = 0 ∧ p.2.2.1.val % 2 = 0)

theorem initial_stock_computed :
    initialStack.card = 36 ∧ ∀ k : Fin 5,
      (initialStack.filter (fun p => paintType p = k)).card = originalStock k := by
  decide +kernel

#print axioms initial_stock_computed
end OMA.S_mo_311875
