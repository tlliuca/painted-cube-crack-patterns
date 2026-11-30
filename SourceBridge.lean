import SourceCoords
import StockCensusFast
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

set_option maxRecDepth 100000

namespace OMA.S_mo_311875

theorem paint_type_eq : ∀ p : Brick, paintType p = CubeGeometry.Census.kind p := by
  simp only [Prod.forall]
  decide +kernel

theorem insert_class_count (T : Finset Brick) (k : Fin 5) :
    (T.filter (fun p => paintType p = k)).card = CubeGeometry.Census.count (fun p => p ∈ T) k := by
  classical
  have he : T.filter (fun p => paintType p = k) =
      Finset.univ.filter (fun p : Brick => p ∈ T ∧ CubeGeometry.Census.kind p = k) := by
    ext p
    simp [paint_type_eq]
  rw [he, Finset.card_filter]
  unfold CubeGeometry.Census.count
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ∈ T ∧ CubeGeometry.Census.kind p = k <;> simp [h]

theorem original_stock_equiv (T : Finset Brick) :
    (∀ k : Fin 5, (T.filter (fun p => paintType p = k)).card = originalStock k) ↔
    CubeGeometry.Census.OriginalStock (fun p => p ∈ T) := by
  simp only [insert_class_count]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩ k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

theorem valid_equiv (T : Finset Brick) :
    ValidAssembly T ↔ CubeGeometry.GlobalCover (fun p => p ∈ T) ∧
      CubeGeometry.GlobalInventory (fun p => p ∈ T) := by
  rw [ValidAssembly, cover_equiv, original_stock_equiv]
  constructor
  · rintro ⟨hc,hs⟩
    exact ⟨hc,(CubeGeometry.Census.stock_iff _ hc).mp hs⟩
  · rintro ⟨hc,hs⟩
    exact ⟨hc,(CubeGeometry.Census.stock_iff _ hc).mpr hs⟩

noncomputable def validAssemblyEquiv :
    {T : Finset Brick // ValidAssembly T} ≃
    {P : CubeGeometry.Brick → Prop // CubeGeometry.GlobalCover P ∧ CubeGeometry.GlobalInventory P} :=
  piecePredicate.subtypeEquiv valid_equiv

theorem valid_card_eq :
    Nat.card {T : Finset Brick // ValidAssembly T} =
    Nat.card {P : CubeGeometry.Brick → Prop // CubeGeometry.GlobalCover P ∧ CubeGeometry.GlobalInventory P} :=
  Nat.card_congr validAssemblyEquiv

#print axioms valid_card_eq
end OMA.S_mo_311875
