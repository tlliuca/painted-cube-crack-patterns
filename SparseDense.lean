import PaintedCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PaintedCube

open scoped BigOperators

private theorem missingTail {V : Type*} (k : ℕ) (v : V) (xs : List (ℕ × V))
    (sorted : ((k,v)::xs).Pairwise fun a b => a.1 < b.1) :
    xs.lookup k = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  exact bne_iff_ne.mpr (ne_of_lt ((List.pairwise_cons.mp sorted).1 p hp))

private theorem sumLookupAt {V : Type*} (w : V → ℕ) (xs : List (ℕ × V))
    (sorted : xs.Pairwise fun a b => a.1 < b.1) (k : ℕ) :
    (xs.map (fun p => if k=p.1 then w p.2 else 0)).sum = (xs.lookup k).elim 0 w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j,v⟩
    rw [List.map_cons, List.sum_cons, ih (List.pairwise_cons.mp sorted).2]
    by_cases he : k=j
    · subst k; simp [missingTail j v xs sorted]
    · simp [he, List.lookup_cons, beq_eq_false_iff_ne.mpr he]

private theorem sumSparse {V : Type*} (w : ℕ → V → ℕ) (xs : List (ℕ × V)) (n : ℕ)
    (sorted : xs.Pairwise fun a b => a.1 < b.1) (bounded : ∀ p ∈ xs, p.1 < n) :
    (xs.map fun p => w p.1 p.2).sum = ∑ i : Fin n, (xs.lookup i.val).elim 0 (w i.val) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    have hk : k < n := bounded (k,v) (List.mem_cons_self)
    have tail := ih (List.pairwise_cons.mp sorted).2 (fun q hq => bounded q (by simp [hq]))
    have rep (i : Fin n) :
        (((k,v)::xs).lookup i.val).elim 0 (w i.val) =
        (if i = (⟨k,hk⟩ : Fin n) then w k v else 0) +
        (xs.lookup i.val).elim 0 (w i.val) := by
      by_cases hi : i = ⟨k,hk⟩
      · subst i; simp [missingTail k v xs sorted]
      · have hne : i.val ≠ k := by intro h; apply hi; exact Fin.ext h
        simp [hi, hne, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
    simp only [rep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      List.map_cons, List.sum_cons, tail]

/-- The merge's explicit sparse Cartesian sum equals the ordinary densely
indexed dot product. Strict ordering supplies unique keys. -/
theorem faceProduct_dense (as bs : List Entry) (n : ℕ) (f g : ℕ × ℕ → ℕ)
    (hf : f (0,0) = 0) (hg : g (0,0) = 0)
    (ha : as.Pairwise fun a b => a.1 < b.1)
    (hb : bs.Pairwise fun a b => a.1 < b.1) (bounded : ∀ p ∈ as, p.1 < n) :
    faceProduct (fun a b => f a.2 * g b.2) as bs =
      ∑ i : Fin n, f ((as.lookup i.val).getD (0,0)) * g ((bs.lookup i.val).getD (0,0)) := by
  have lookupRow (a : Entry) : rowWeight (fun p q => f p.2 * g q.2) a bs =
      f a.2 * g ((bs.lookup a.1).getD (0,0)) := by
    unfold rowWeight
    rw [sumLookupAt (fun v => f a.2 * g v) bs hb a.1]
    cases bs.lookup a.1 <;> simp [hg]
  unfold faceProduct
  simp only [lookupRow]
  have dense := sumSparse (fun k v => f v * g ((bs.lookup k).getD (0,0))) as n ha bounded
  rw [dense]
  apply Finset.sum_congr rfl
  intro i _
  cases as.lookup i.val <;> simp [hf]

#print axioms faceProduct_dense
end PaintedCube
