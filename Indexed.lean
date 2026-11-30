import PaintedCore
import CubeSemantics
import Mathlib.Algebra.BigOperators.Fin

namespace PaintedCube.Indexed

open scoped BigOperators
abbrev Choice := Fin octants.length
def choice (i : Choice) := octants.get i
def face (x : ℕ) : Fin 15 := ⟨x % 15, Nat.mod_lt _ (by decide)⟩
def labels : Contraction.Labels Choice (Fin 15) :=
  ⟨fun i => face (choice i).x, fun i => face (choice i).y, fun i => face (choice i).z⟩
def short (i : Choice) := (choice i).short
def hand (i : Choice) := (choice i).hand

def grade (opposite : Bool) (i : Choice) : ℕ :=
  9*(short i-2)+(if opposite then 1-hand i else hand i)
def weightAt (opposite : Bool) (i : Choice) : ℕ := (2^70) ^ grade opposite i

def ValidCodes : Prop := ∀ o ∈ octants, o.x < 15 ∧ o.y < 15 ∧ o.z < 15

private theorem bag_sum (xs : List Octant) (w : Octant → ℕ) (x y z : ℕ) :
    ((localCell (xs.filter (fun o => o.z == z)) y x).map w).sum =
    (xs.map fun o => if o.x=x ∧ o.y=y ∧ o.z=z then w o else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold localCell localRow at ih ⊢
    by_cases hx : a.x=x <;> by_cases hy : a.y=y <;> by_cases hz : a.z=z <;>
      simp [hx,hy,hz,beq_iff_eq,ih, -List.filter_filter]

private theorem sum_index {A : Type*} (xs : List A) (w : A → ℕ) :
    (xs.map w).sum = ∑ i : Fin xs.length, w (xs.get i) := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem concrete_population (h : ValidCodes) (x y z : Fin 15) (dir : Bool) :
    PaintedCube.population (byFace z.val) y.val x.val dir =
      Contraction.population labels (weightAt dir) x y z := by
  unfold PaintedCube.population byFace
  rw [bag_sum, sum_index]
  unfold Contraction.population Contraction.bucket
  apply Finset.sum_congr rfl
  intro i _
  have hs := h (choice i) (List.get_mem _ _)
  have same (k : Fin 15) (n : ℕ) (hn : n < 15) : k = face n ↔ k.val = n := by
    rw [Fin.ext_iff]; simp [face,Nat.mod_eq_of_lt hn]
  change (if (choice i).x=x.val ∧ (choice i).y=y.val ∧ (choice i).z=z.val then
      weight (choice i) dir else 0) =
    if x=labels.x i then (if y=labels.y i ∧ z=labels.z i then weightAt dir i else 0) else 0
  have hw : weight (choice i) dir = weightAt dir i := by
    unfold weight pack bits weightAt grade short hand
    rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  simp only [labels,same _ _ hs.1,same _ _ hs.2.1,same _ _ hs.2.2,hw]
  split_ifs <;> grind

#print axioms concrete_population
end PaintedCube.Indexed
