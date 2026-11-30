import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace PaintedCube.Contraction

open scoped BigOperators

variable {R K A B : Type*} [CommSemiring R] [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]

/-- Sum of weights of the elements carrying one label. -/
def bucket (label : A → K) (wt : A → R) (k : K) : R :=
  ∑ a : A, if k = label a then wt a else 0

/-- Contracting two grouped populations along their common label gives the
sum over exactly the ordered pairs with equal labels. -/
theorem contract_label (la : A → K) (lb : B → K) (f : A → R) (g : B → R) :
    (∑ k : K, bucket la f k * bucket lb g k) =
    ∑ a : A, ∑ b : B, if la a = lb b then f a * g b else 0 := by
  simp only [bucket, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have term (k : K) :
      (if k = la a then f a else 0) * (if k = lb b then g b else 0) =
      (if k = la a then (if la a = lb b then f a*g b else 0) else 0) := by
    by_cases h : k = la a
    · subst k; by_cases hh : la a = lb b <;> simp [hh]
    · simp [h]
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, if_true]

section Cube

variable {O F : Type*} [Fintype O] [Fintype F] [DecidableEq F]

/-- Three internal face labels of a local choice, in world x,y,z order. -/
structure Labels (O F : Type*) where
  x : O → F
  y : O → F
  z : O → F

abbrev Pair (O : Type*) := O × O
abbrev Slab (O : Type*) := Pair O × Pair O
abbrev FacePair (F : Type*) := F × F

def pairLabel (k : O → F) (p : Pair O) : FacePair F := (k p.1,k p.2)

def pairWeight (e : Labels O F) (f g : O → R) (p : Pair O) : R :=
  if e.x p.1 = e.x p.2 then f p.1 * g p.2 else 0

/-- Table for an x-aligned pair. It retains the ordered pairs of its z and y
labels, and tests the common x interface in pairWeight. -/
def domino (e : Labels O F) (f g : O → R) (z y : FacePair F) : R :=
  bucket (pairLabel e.y) (fun p => if z = pairLabel e.z p then pairWeight e f g p else 0) y

/-- Table for a y-aligned pair of x-pairs. -/
def slab (e : Labels O F) (f g : O → R) (z₀ z₁ : FacePair F) : R :=
  ∑ y : FacePair F, domino e f g z₀ y * domino e g f z₁ y

def slabZ (e : Labels O F) (s : Slab O) : FacePair F × FacePair F :=
  (pairLabel e.z s.1,pairLabel e.z s.2)

def slabWeight (e : Labels O F) (f g : O → R) (s : Slab O) : R :=
  if pairLabel e.y s.1 = pairLabel e.y s.2 then
    pairWeight e f g s.1 * pairWeight e g f s.2 else 0

theorem slab_is_bucket (e : Labels O F) (f g : O → R) (u v : FacePair F) :
    slab e f g u v = bucket (slabZ e) (slabWeight e f g) (u,v) := by
  unfold slab domino
  rw [contract_label]
  conv_rhs => unfold bucket; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hu : u = pairLabel e.z p <;> by_cases hv : v = pairLabel e.z q <;>
    by_cases hy : pairLabel e.y p = pairLabel e.y q <;>
    simp [slabZ, slabWeight, hu,hv,hy,Prod.mk.injEq]

/-- Weight of the eight explicit local choices, arranged as two z-slabs;
each slab is two y-neighbors, each y-position contains two x-neighbors. -/
def cubeWeight (e : Labels O F) (f g : O → R) (a b : Slab O) : R :=
  if slabZ e a = slabZ e b then slabWeight e f g a * slabWeight e g f b else 0

/-- The sum over all ordered eight-tuples, with all twelve interface tests,
equals the contraction with four boundary z labels left until the final step. -/
theorem cube_contraction (e : Labels O F) (f g : O → R) :
    (∑ a : Slab O, ∑ b : Slab O, cubeWeight e f g a b) =
      ∑ u : FacePair F, ∑ v : FacePair F, slab e f g u v * slab e g f u v := by
  calc
    _ = ∑ z : FacePair F × FacePair F, bucket (slabZ e) (slabWeight e f g) z * bucket (slabZ e) (slabWeight e g f) z :=
      (contract_label (slabZ e) (slabZ e) (slabWeight e f g) (slabWeight e g f)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [slab_is_bucket]

/-- All twelve interfaces, grouped as the four x contacts, two pairs of y contacts,
and the tuple of four z contacts. -/
def allSeams (e : Labels O F) (a b : Slab O) : Prop :=
  e.x a.1.1=e.x a.1.2 ∧ e.x a.2.1=e.x a.2.2 ∧
  e.x b.1.1=e.x b.1.2 ∧ e.x b.2.1=e.x b.2.2 ∧
  pairLabel e.y a.1=pairLabel e.y a.2 ∧
  pairLabel e.y b.1=pairLabel e.y b.2 ∧ slabZ e a=slabZ e b

instance (e : Labels O F) (a b : Slab O) : Decidable (allSeams e a b) := by
  unfold allSeams; infer_instance

def exponent (f g : O → ℕ) (a b : Slab O) : ℕ :=
  ((f a.1.1 + g a.1.2) + (g a.2.1 + f a.2.2)) +
  ((g b.1.1 + f b.1.2) + (f b.2.1 + g b.2.2))

omit [Fintype O] [Fintype F] in
theorem cube_monomial (e : Labels O F) (f g : O → ℕ) (base : R) (a b : Slab O) :
    cubeWeight e (fun o => base ^ f o) (fun o => base ^ g o) a b =
      if allSeams e a b then base ^ exponent f g a b else 0 := by
  unfold allSeams cubeWeight slabWeight pairWeight exponent
  split_ifs <;> simp_all [pow_add]

open Polynomial in
theorem count_coeff (e : Labels O F) (f g : O → ℕ) (n : ℕ) :
    ((Finset.univ : Finset (Slab O × Slab O)).filter
      (fun v => allSeams e v.1 v.2 ∧ exponent f g v.1 v.2 = n)).card =
      ((∑ u : FacePair F, ∑ v : FacePair F,
        slab e (fun o => (X : ℕ[X]) ^ f o) (fun o => X ^ g o) u v *
        slab e (fun o => X ^ g o) (fun o => X ^ f o) u v)).coeff n := by
  rw [← cube_contraction]
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Polynomial.finsetSum_coeff, cube_monomial]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : allSeams e a b <;> by_cases he : exponent f g a b=n <;>
    simp [h,he,Polynomial.coeff_X_pow] <;> exact Ne.symm he

/-- With four z-face labels fixed, this is the family whose inventory
coefficient the numeric implementation reads before summing over the labels. -/
def sliceChoices (e : Labels O F) (u v : FacePair F) : Finset (Slab O × Slab O) :=
  Finset.univ.filter fun p => (u,v)=slabZ e p.1 ∧ (u,v)=slabZ e p.2 ∧ allSeams e p.1 p.2

theorem fixed_weight (e : Labels O F) (f g : O → R) (u v : FacePair F) :
    slab e f g u v * slab e g f u v =
    ∑ a : Slab O, ∑ b : Slab O,
      if (u,v)=slabZ e a ∧ (u,v)=slabZ e b then cubeWeight e f g a b else 0 := by
  simp only [slab_is_bucket, bucket, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold cubeWeight
  split_ifs <;> simp_all

theorem fixed_generating_sum (e : Labels O F) (f g : O → ℕ) (base : R) (u v : FacePair F) :
    slab e (fun o => base ^ f o) (fun o => base ^ g o) u v *
    slab e (fun o => base ^ g o) (fun o => base ^ f o) u v =
      ∑ p ∈ sliceChoices e u v, base ^ exponent f g p.1 p.2 := by
  rw [fixed_weight]
  unfold sliceChoices
  conv_rhs => rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [cube_monomial]
  split_ifs <;> simp_all <;> grind

#print axioms fixed_generating_sum

#print axioms count_coeff

end Cube
end PaintedCube.Contraction
namespace PaintedCube.Contraction

open scoped BigOperators

abbrev Sides := Fin 2 × Fin 2 × Fin 2

variable {O F : Type*}

/-- Coordinates are x,y,z. In the nested pair representation, z indexes
slabs, y indexes rows, and x indexes the two positions in each row. -/
def groupSides (a : Sides → O) : Slab O × Slab O :=
  (((a (0,0,0),a (1,0,0)),(a (0,1,0),a (1,1,0))),
   ((a (0,0,1),a (1,0,1)),(a (0,1,1),a (1,1,1))))

def readSide (t : Slab O × Slab O) (s : Sides) : O :=
  let slab := if s.2.2 = 0 then t.1 else t.2
  let pair := if s.2.1 = 0 then slab.1 else slab.2
  if s.1 = 0 then pair.1 else pair.2

def sidesEquiv : (Sides → O) ≃ Slab O × Slab O where
  toFun := groupSides
  invFun := readSide
  left_inv a := by
    ext ⟨i,j,k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  right_inv := by rintro ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl

/-- The two octants meeting at each coordinate plane have equal projected
signatures for each fixed choice of the two transverse side bits. -/
def worldSeams (e : Labels O F) (a : Sides → O) : Prop :=
  (∀ j k : Fin 2, e.x (a (0,j,k)) = e.x (a (1,j,k))) ∧
  (∀ i k : Fin 2, e.y (a (i,0,k)) = e.y (a (i,1,k))) ∧
  (∀ i j : Fin 2, e.z (a (i,j,0)) = e.z (a (i,j,1)))

theorem worldSeams_iff (e : Labels O F) (a : Sides → O) :
    worldSeams e a ↔ allSeams e (groupSides a).1 (groupSides a).2 := by
  simp only [worldSeams, Fin.forall_fin_two, allSeams, groupSides, pairLabel, slabZ,
    Prod.mk.injEq]
  tauto

/-- Local coordinates in octant s are reflected in every upper-half axis. -/
def oddSide (s : Sides) : Bool := (s.1.val + s.2.1.val + s.2.2.val) % 2 == 1

def gradeSum (f g : O → ℕ) (a : Sides → O) : ℕ :=
  ∑ s : Sides, if oddSide s then g (a s) else f (a s)

theorem gradeSum_eq (f g : O → ℕ) (a : Sides → O) :
    gradeSum f g a = exponent f g (groupSides a).1 (groupSides a).2 := by
  simp [gradeSum, groupSides, exponent, Fintype.sum_prod_type, Fin.sum_univ_two, oddSide]
  ac_rfl

def handAt (hand : O → ℕ) (a : Sides → O) (s : Sides) : ℕ :=
  if oddSide s then 1 - hand (a s) else hand (a s)

/-- Every octant contributes at least two doubled short-side units; its chosen
corner contributes either zero or one unit of the handedness inventory. -/
theorem inventory_iff (short hand : O → ℕ) (a : Sides → O)
    (hs : ∀ o, 2 ≤ short o) (hh : ∀ o, hand o ≤ 1) :
    exponent (fun o => 9*(short o-2)+hand o) (fun o => 9*(short o-2)+(1-hand o))
      (groupSides a).1 (groupSides a).2 = 76 ↔
    (∑ s : Sides, short (a s)) = 24 ∧ (∑ s : Sides, handAt hand a s) = 4 := by
  rw [← gradeSum_eq]
  have calcGrade : gradeSum (fun o => 9*(short o-2)+hand o)
      (fun o => 9*(short o-2)+(1-hand o)) a =
      9*(∑ s : Sides, (short (a s)-2)) + ∑ s : Sides, handAt hand a s := by
    rw [gradeSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [handAt]; split <;> rfl
  have calcShort : (∑ s : Sides, short (a s)) =
      (∑ s : Sides, (short (a s)-2)) + 16 := by
    calc
      _ = ∑ s : Sides, ((short (a s)-2) + 2) := by
        apply Finset.sum_congr rfl
        intro s _
        exact (Nat.sub_add_cancel (hs (a s))).symm
      _ = _ := by rw [Finset.sum_add_distrib]; norm_num [Sides]
  have bound : (∑ s : Sides, handAt hand a s) ≤ 8 := by
    calc
      _ ≤ ∑ _s : Sides, 1 := by
        apply Finset.sum_le_sum
        intro s _
        unfold handAt
        split
        · omega
        · exact hh _
      _ = _ := by norm_num [Sides]
  rw [calcGrade, calcShort]
  omega

#print axioms inventory_iff

end PaintedCube.Contraction


namespace PaintedCube.Inventory

def packed (base : Nat) (ls : List Nat) : Nat := (ls.map (base ^ ·)).sum

def higher : List Nat → List Nat
  | [] => []
  | 0::xs => higher xs
  | (a+1)::xs => a :: higher xs

private theorem highLength (xs : List Nat) : (higher xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [higher]
  | cons x xs ih => cases x <;> simp [higher] <;> omega

private theorem highCount (xs : List Nat) (k : Nat) :
    (higher xs).count k = xs.count (k+1) := by
  induction xs with
  | nil => simp [higher]
  | cons x xs ih =>
    cases x with
    | zero => simp [higher, ih]
    | succ x =>
      by_cases hx : x = k
      · subst x; simp [higher, ih]
      · simp [higher, ih, hx]

private theorem peel (b : Nat) (xs : List Nat) :
    packed b xs = xs.count 0 + b * packed b (higher xs) := by
  induction xs with
  | nil => simp [packed, higher]
  | cons x xs ih =>
    cases x with
    | zero =>
      simp only [higher, packed, List.map_cons, List.sum_cons, pow_zero, List.count_cons_self]
      unfold packed at ih
      omega
    | succ x =>
      simp only [List.count_cons, higher, packed, List.map_cons, List.sum_cons,
        Nat.add_one_ne_zero, beq_iff_eq, ite_false, pow_succ, Nat.mul_add]
      unfold packed at ih
      rw [ih]
      simp [Nat.mul_comm, Nat.add_left_comm]

/-- With fewer than `b` terms, the base-`b` digit records the exact multiplicity. -/
theorem digit_eq_count (b k : Nat) (xs : List Nat) (h : xs.length < b) :
    (packed b xs / b^k) % b = xs.count k := by
  induction k generalizing xs with
  | zero =>
    have hz : xs.count 0 < b := lt_of_le_of_lt List.count_le_length h
    simp [peel b xs, Nat.mod_eq_of_lt hz]
  | succ k ih =>
    have hz : xs.count 0 < b := lt_of_le_of_lt List.count_le_length h
    have hb : 0 < b := by omega
    rw [show b^(k+1) = b * b^k by rw [pow_succ, Nat.mul_comm], ← Nat.div_div_eq_div_mul,
      peel b xs, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hz, Nat.zero_add]
    exact (ih _ (lt_of_le_of_lt (highLength xs) h)).trans (highCount xs k)


@[simp] theorem packed_append (b : Nat) (xs ys : List Nat) :
    packed b (xs ++ ys) = packed b xs + packed b ys := by
  simp [packed]

theorem packed_shift (b d : Nat) (xs : List Nat) :
    packed b (xs.map (d + ·)) = b ^ d * packed b xs := by
  induction xs with
  | nil => simp [packed]
  | cons x xs ih =>
    change b^(d+x) + packed b (xs.map (d+·)) = b^d * (b^x + packed b xs)
    rw [pow_add, ih, Nat.mul_add]

theorem packed_product (b : Nat) (xs ys : List Nat) :
    packed b (xs.flatMap fun x => ys.map (x+·)) = packed b xs * packed b ys := by
  induction xs with
  | nil => simp [packed]
  | cons x xs ih =>
    rw [List.flatMap_cons, packed_append, packed_shift, ih]
    change _ = (b^x + packed b xs) * packed b ys
    rw [Nat.add_mul]

/-- With a power-of-two base, projection can use a right bit shift. -/
theorem bitDigit_eq_count (width k : Nat) (xs : List Nat) (h : xs.length < 2^width) :
    ((packed (2^width) xs >>> (width*k)) % (2^width)) = xs.count k := by
  simpa [Nat.shiftRight_eq_div_pow, ← pow_mul] using digit_eq_count (2^width) k xs h

#print axioms bitDigit_eq_count

end PaintedCube.Inventory


namespace PaintedCube.Contraction
open scoped BigOperators
open Polynomial

private theorem materialize {A : Type*} (s : Finset A) (f : A → ℕ) (b n : ℕ) :
    ∃ xs : List ℕ, xs.length = s.card ∧
      Inventory.packed b xs = ∑ a ∈ s, b ^ f a ∧
      xs.count n = ∑ a ∈ s, ((X : ℕ[X]) ^ f a).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [Inventory.packed], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨xs,hlen,hp,hc⟩ := ih
    refine ⟨f a :: xs, by simp [hlen,ha], ?_, ?_⟩
    · simp [Inventory.packed] at hp ⊢
      rw [hp, Finset.sum_insert ha]
    · rw [Finset.sum_insert ha, List.count_cons, hc]
      by_cases h : f a = n
      · subst n; simp [Polynomial.coeff_X_pow, Nat.add_comm]
      · simp [h, Ne.symm h, Polynomial.coeff_X_pow]

private theorem digit_equals_coefficient {A : Type*} (s : Finset A) (f : A → ℕ)
    (w n : ℕ) (h : s.card < 2^w) :
    (((∑ a ∈ s, (2^w)^f a) >>> (w*n)) % 2^w) =
      (∑ a ∈ s, (X : ℕ[X])^f a).coeff n := by
  obtain ⟨xs,hlen,hp,hc⟩ := materialize s f (2^w) n
  rw [← hp, Inventory.bitDigit_eq_count w n xs (hlen.trans_lt h), hc,
    Polynomial.finsetSum_coeff]

variable {O F : Type*} [Fintype O] [Fintype F] [DecidableEq F]

/-- The number of compatible choices at one inventory grade, computed by summing
digits of the staged contractions. At most card(O)^8 choices contribute to any
one coefficient, so the packed evaluations suffer no carry between grades. -/
theorem count_by_digits (e : Labels O F) (f g : O → ℕ) (w n : ℕ)
    (bound : Fintype.card O ^ 8 < 2 ^ w) :
    ((Finset.univ : Finset (Slab O × Slab O)).filter
      (fun v => allSeams e v.1 v.2 ∧ exponent f g v.1 v.2 = n)).card =
      ∑ u : FacePair F, ∑ v : FacePair F,
        ((slab e (fun o => (2^w)^f o) (fun o => (2^w)^g o) u v *
          slab e (fun o => (2^w)^g o) (fun o => (2^w)^f o) u v) >>> (w*n)) % 2^w := by
  rw [count_coeff]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [fixed_generating_sum, fixed_generating_sum]
  apply Eq.symm
  apply digit_equals_coefficient
  apply lt_of_le_of_lt (Finset.card_le_univ _)
  have hcard : Fintype.card (Slab O × Slab O) = Fintype.card O ^ 8 := by
    simp only [Slab, Pair, Fintype.card_prod]
    ring
  exact hcard.trans_lt bound

#print axioms count_by_digits

instance (e : Labels O F) (a : Sides → O) : Decidable (worldSeams e a) := by
  unfold worldSeams; infer_instance

private theorem world_count_eq (e : Labels O F) (f g : O → ℕ) (n : ℕ) :
    ((Finset.univ : Finset (Sides → O)).filter
      (fun a => worldSeams e a ∧ gradeSum f g a = n)).card =
    ((Finset.univ : Finset (Slab O × Slab O)).filter
      (fun v => allSeams e v.1 v.2 ∧ exponent f g v.1 v.2 = n)).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter]
  let weight : Slab O × Slab O → ℕ := fun v =>
    if allSeams e v.1 v.2 ∧ exponent f g v.1 v.2 = n then 1 else 0
  change _ = ∑ v, weight v
  rw [← (sidesEquiv (O:=O)).sum_comp weight]
  apply Finset.sum_congr rfl
  intro a _
  simp only [weight, sidesEquiv, Equiv.coe_fn_mk, worldSeams_iff, gradeSum_eq]

/-- The inputs are actual indexed local choices with independently specified
coordinates and inventories. The output is a sum of digits, each obtained by
the x-pair, y-slab, z-join contraction. -/
theorem painted_count_by_digits (e : Labels O F) (short hand : O → ℕ)
    (hs : ∀ o, 2 ≤ short o) (hh : ∀ o, hand o ≤ 1) (bound : Fintype.card O ^ 8 < 2 ^ 70) :
    ((Finset.univ : Finset (Sides → O)).filter fun a =>
      worldSeams e a ∧ (∑ s : Sides, short (a s)) = 24 ∧
        (∑ s : Sides, handAt hand a s) = 4).card =
    let f := fun o => 9*(short o-2)+hand o
    let g := fun o => 9*(short o-2)+(1-hand o)
    ∑ u : FacePair F, ∑ v : FacePair F,
        ((slab e (fun o => (2^70)^f o) (fun o => (2^70)^g o) u v *
          slab e (fun o => (2^70)^g o) (fun o => (2^70)^f o) u v) >>> (70*76)) % 2^70 := by
  dsimp only
  rw [← count_by_digits _ _ _ _ _ bound, ← world_count_eq]
  congr 1
  ext a
  simp [gradeSum_eq, inventory_iff _ _ _ hs hh]

#print axioms painted_count_by_digits

end PaintedCube.Contraction


namespace PaintedCube.Contraction
open scoped BigOperators
variable {O F R : Type*} [Fintype O] [Fintype F] [DecidableEq F] [CommSemiring R]

/-- The weighted histogram of occurrences in one complete face-label cell. -/
def population (e : Labels O F) (w : O → R) (x y z : F) : R :=
  bucket e.x (fun o => if y=e.y o ∧ z=e.z o then w o else 0) x

theorem domino_population (e : Labels O F) (f g : O → R) (z y : FacePair F) :
    domino e f g z y = ∑ x : F, population e f x y.1 z.1 * population e g x y.2 z.2 := by
  unfold population
  rw [contract_label]
  conv_lhs => unfold domino bucket; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rcases z with ⟨z₀,z₁⟩
  rcases y with ⟨y₀,y₁⟩
  simp only [pairLabel, pairWeight, Prod.mk.injEq]
  split_ifs <;> simp_all

#print axioms domino_population
end PaintedCube.Contraction
