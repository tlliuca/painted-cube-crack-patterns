import Indexed
import SparseDense
import PaintedLookup
import Mathlib.Logic.Equiv.Fin.Basic

namespace PaintedCube.Indexed
open scoped BigOperators
abbrev Key := Fin 15 × Fin 15

def table (z : Key) : List Entry := PaintedCube.domino (profile (byFace z.1)) (profile (byFace z.2))

private def RowOK (n : ℕ) (p : List Entry) :=
  p.length ≤ n ∧ p.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ p, t.1 < n

private theorem table_mem (z : Key) : table z ∈ dominos := by
  apply List.mem_flatMap.mpr
  exact ⟨z.1.val,List.mem_range.mpr z.1.isLt,List.mem_map.mpr ⟨z.2.val,List.mem_range.mpr z.2.isLt,rfl⟩⟩

private theorem merge_dense (n fuel : ℕ) (a b : List Entry) (ha : RowOK n a) (hb : RowOK n b)
    (hf : 2*n ≤ fuel) :
    slabAux fuel a b (0,0) =
      ((∑ i : Fin n, ((a.lookup i.val).getD (0,0)).1 * ((b.lookup i.val).getD (0,0)).2),
       (∑ i : Fin n, ((a.lookup i.val).getD (0,0)).2 * ((b.lookup i.val).getD (0,0)).1)) := by
  rw [slabAux_correct _ _ _ _ ha.2.1 hb.2.1 (by have := ha.1; have := hb.1; omega)]
  have fwdE := faceProduct_dense a b n Prod.fst Prod.snd rfl rfl ha.2.1 hb.2.1 ha.2.2
  have revE := faceProduct_dense a b n Prod.snd Prod.fst rfl rfl ha.2.1 hb.2.1 ha.2.2
  simpa only [Nat.zero_add,fwd,rev] using Prod.ext fwdE revE

structure TableCertificates : Prop where
  valid : ValidCodes
  profileRows : ∀ z : Fin 15, ∀ p ∈ profile (byFace z.val), RowOK 15 p.2
  dominoRows : ∀ p ∈ dominos, RowOK 225 p

private theorem get_row_ok (h : TableCertificates) (z y : Fin 15) :
    RowOK 15 (((profile (byFace z.val)).lookup y.val).getD []) := by
  rw [profile_get_line _ y.isLt]
  by_cases he : (localRow (byFace z.val) y.val).isEmpty
  · rw [line_of_empty _ _ he]; simp [RowOK]
  · exact h.profileRows z (y.val,_) ((mem_profile _ _ _).2 ⟨y.isLt,he,rfl⟩)

theorem table_lookup (h : TableCertificates) (z y : Key) :
    ((table z).lookup (15*y.1.val+y.2.val)).getD (0,0) =
      (Contraction.domino labels (weightAt false) (weightAt true) z y,
       Contraction.domino labels (weightAt true) (weightAt false) z y) := by
  rw [table, domino_lookup _ _ y.1.isLt y.2.isLt,
    merge_dense 15 30 _ _ (get_row_ok h z.1 y.1) (get_row_ok h z.2 y.2) (by decide),
    Contraction.domino_population, Contraction.domino_population]
  simp only [profile_population _ y.1.isLt (Fin.isLt _),profile_population _ y.2.isLt (Fin.isLt _),
    concrete_population h.valid]

private theorem sum225 (f : ℕ → ℕ) :
    (∑ i : Fin 225, f i.val) = ∑ z : Key, f (15*z.1.val+z.2.val) := by
  let e : Key ≃ Fin 225 := finProdFinEquiv
  rw [← e.sum_comp (fun i : Fin 225 => f i.val)]
  apply Finset.sum_congr rfl
  intro i _
  simp [e,finProdFinEquiv,Nat.add_comm]

theorem table_join (h : TableCertificates) (u v : Key) :
    join (table u) (table v) =
        ((Contraction.slab labels (weightAt false) (weightAt true) u v *
          Contraction.slab labels (weightAt true) (weightAt false) u v) >>> (70*76)) % 2^70 := by
  unfold join
  rw [merge_dense 225 450 _ _ (h.dominoRows _ (table_mem u)) (h.dominoRows _ (table_mem v)) (by decide)]
  rw [sum225 (fun i => (((table u).lookup i).getD (0,0)).1 * (((table v).lookup i).getD (0,0)).2),
    sum225 (fun i => (((table u).lookup i).getD (0,0)).2 * (((table v).lookup i).getD (0,0)).1)]
  simp only [table_lookup h, Contraction.slab, bits]

private theorem rangeSum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · simp

private theorem sumFlat {A B : Type*} (xs : List A) (g : A → List B) (f : B → ℕ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem table_sum (p : List Entry → ℕ) :
    (dominos.map p).sum = ∑ z : Key, p (table z) := by
  unfold dominos
  rw [sumFlat,rangeSum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.map_map]
  exact rangeSum 15 _

theorem total_eq_contraction (h : TableCertificates) :
    patternCount = ∑ u : Key, ∑ v : Key,
        ((Contraction.slab labels (weightAt false) (weightAt true) u v *
          Contraction.slab labels (weightAt true) (weightAt false) u v) >>> (70*76)) % 2^70 := by
  rw [patternCount,total_eq_allPairs,allPairs,table_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [table_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact table_join h u v

#print axioms total_eq_contraction
end PaintedCube.Indexed
