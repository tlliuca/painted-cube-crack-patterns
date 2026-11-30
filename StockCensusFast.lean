import CubeBase
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CubeGeometry.Census

open scoped BigOperators

instance brickCellDecidable (p s c) : Decidable (inBrick p s c) := by
  unfold inBrick; dsimp; infer_instance

def mediumFace (p : Brick) : Nat := if p.2.2.1.val=0 ∨ p.2.2.1.val=4 then 1 else 0

def kind (p : Brick) : Fin 5 :=
  if mediumFace p = 0 then (if shortFace p=0 then 0 else 2)
  else if shortFace p = 0 then 1 else if cornerOfHand p = 1 then 3 else 4

def surfaceAt (c : Cell) : Nat :=
    (if c.1=0 then 1 else 0) + (if c.2.1=0 then 1 else 0) + (if c.2.2=0 then 1 else 0)

def mass (p : Brick) (w : Cell → Nat) : Nat :=
    ∑ s : Side, ∑ c : Cell, if inBrick p s c then w c else 0

/-- In order, count volume, surface units and corners of one placed brick. -/

instance (f : Fragment) (c : Cell) : Decidable (inFragment f c) := by unfold inFragment; dsimp; infer_instance

def rods (f : Fragment) : Nat := if f.2.1.val = 2 then 1 else 2
def wallUnits (f : Fragment) : Nat :=
  rods f + (if f.2.1.val = 0 then 3 else 0) + 3 * localShort f
def atCorner (f : Fragment) : Nat := if f.2.1.val = 0 ∧ f.2.2.val = 0 then 1 else 0

def localMass (f : Fragment) (w : Cell → Nat) :=
  ∑ c : Cell, if inFragment f c then w c else 0
def cutTotal (p : Brick) (f : Fragment → Nat) :=
  ∑ s : Side, if present s p then f (cut s p) else 0

private theorem local_census : ∀ f : Fragment,
    localMass f (fun _ => 1) = 3 * rods f ∧ localMass f surfaceAt = wallUnits f ∧
    localMass f (fun c => if c = (0,0,0) then 1 else 0) = atCorner f := by
  simp only [Prod.forall]; decide +kernel

private theorem cut_census : ∀ p : Brick,
    cutTotal p (fun f => 3*rods f) = 6 ∧
    cutTotal p wallUnits = 2 + 3*mediumFace p + 6*shortFace p ∧
    cutTotal p atCorner = mediumFace p * shortFace p := by
  simp only [Prod.forall]; decide +kernel

private theorem mass_cut (p : Brick) (w : Cell → Nat) (f : Fragment → Nat)
    (hw : ∀ a, localMass a w = f a) : mass p w = cutTotal p f := by
  unfold mass cutTotal
  apply Finset.sum_congr rfl
  intro s _
  by_cases hp : present s p
  · simp only [hp, if_true, ← hw, localMass]
    apply Finset.sum_congr rfl
    intro c _
    simp only [cells_split, hp, true_and]
  · simp [cells_split, hp]

private theorem brick_census (p : Brick) :
    mass p (fun _ => 1) = 6 ∧
    mass p surfaceAt = 2 + 3*mediumFace p + 6*shortFace p ∧
    mass p (fun c => if c = (0,0,0) then 1 else 0) = mediumFace p * shortFace p := by
  exact ⟨(mass_cut p _ _ (fun f => (local_census f).1)).trans (cut_census p).1,
    (mass_cut p _ _ (fun f => (local_census f).2.1)).trans (cut_census p).2.1,
    (mass_cut p _ _ (fun f => (local_census f).2.2)).trans (cut_census p).2.2⟩


private theorem count_cell (P : Brick → Prop) [DecidablePred P] (h : GlobalCover P)
    (s : Side) (c : Cell) (w : Nat) :
    (∑ p : Brick, if P p then (if inBrick p s c then w else 0) else 0) = w := by
  obtain ⟨p,⟨h₁,h₂⟩,hu⟩ := h s c
  rw [Finset.sum_eq_single p]
  · simp [h₁,h₂]
  · intro q _ hn
    by_cases hp : P q <;> simp only [hp,if_true,if_false]
    have hc : ¬ inBrick q s c := fun hq => hn (hu _ ⟨hp,hq⟩)
    simp [hc]
  · simp

theorem total_mass (P : Brick → Prop) [DecidablePred P] (h : GlobalCover P) (w : Cell → Nat) :
    (∑ p : Brick, if P p then mass p w else 0) = ∑ _s : Side, ∑ c : Cell, w c := by
  have expand (p : Brick) :
      (if P p then mass p w else 0) =
        ∑ s : Side, ∑ c : Cell, if P p then (if inBrick p s c then w c else 0) else 0 := by
    by_cases hp : P p <;> simp [hp,mass]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [count_cell P h]

/-- Five stock totals in the order L, LM, LS, LMS-positive, LMS-negative. -/
noncomputable def count (P : Brick → Prop) (k : Fin 5) : Nat := by
  classical exact ∑ p : Brick, if P p ∧ kind p = k then 1 else 0

theorem by_kind (P : Brick → Prop) [DecidablePred P] (w : Fin 5 → Nat) :
    (∑ p : Brick, if P p then w (kind p) else 0) =
      ∑ k : Fin 5, w k * count P k := by
  classical
  unfold count
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  symm
  rw [Finset.sum_eq_single (kind p)]
  · by_cases hp : P p <;> simp [hp]
  · intro q _ ne
    simp [Ne.symm ne]
  · simp


def value (v0 v1 v2 v3 v4 : Nat) (k : Fin 5) : Nat :=
  match k.val with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4

theorem decode (P : Brick → Prop) [DecidablePred P] (f : Brick → Nat)
    (c0 c1 c2 c3 c4 : Nat) (h : ∀ p, f p = value c0 c1 c2 c3 c4 (kind p)) :
    (∑ p : Brick, if P p then f p else 0) =
    c0*count P 0 + c1*count P 1 + c2*count P 2 + c3*count P 3 + c4*count P 4 := by
  simp_rw [h]
  rw [by_kind]
  simp [Fin.sum_univ_succ, value, Nat.add_assoc]

private theorem simple_census : ∀ p : Brick,
    value 6 6 6 6 6 (kind p) = 6 ∧
    value 2 5 8 11 11 (kind p) = 2 + 3*mediumFace p + 6*shortFace p ∧
    value 0 0 0 1 1 (kind p) = mediumFace p * shortFace p ∧
    value 0 0 1 1 1 (kind p) = shortFace p ∧
    value 0 0 0 1 0 (kind p) = cornerOfHand p := by
  simp only [Prod.forall]; decide +kernel

private theorem totals :
    (∑ _s : Side, ∑ _c : Cell, (1:Nat)) = 216 ∧
    (∑ _s : Side, ∑ c : Cell, surfaceAt c) = 216 ∧
    (∑ _s : Side, ∑ c : Cell, if c = (0,0,0) then 1 else 0) = 8 := by decide +kernel

def OriginalStock (P : Brick → Prop) : Prop :=
  count P 0 = 8 ∧ count P 1 = 16 ∧ count P 2 = 4 ∧ count P 3 = 4 ∧ count P 4 = 4

/-- For a complete geometric cover, the two scores give precisely the five
physical multiplicities produced by the specified initial painting. -/
theorem stock_iff (P : Brick → Prop) (hP : GlobalCover P) : OriginalStock P ↔ GlobalInventory P := by
  classical
  have hv := total_mass P hP (fun _ => 1)
  have ha := total_mass P hP surfaceAt
  have hc := total_mass P hP (fun c => if c = (0,0,0) then 1 else 0)
  rw [decode P _ 6 6 6 6 6 (fun p => (brick_census p).1.trans (simple_census p).1.symm),
    totals.1] at hv
  rw [decode P _ 2 5 8 11 11 (fun p => (brick_census p).2.1.trans (simple_census p).2.1.symm),
    totals.2.1] at ha
  rw [decode P _ 0 0 0 1 1 (fun p => (brick_census p).2.2.trans (simple_census p).2.2.1.symm),
    totals.2.2] at hc
  unfold GlobalInventory OriginalStock
  rw [decode P shortFace 0 0 1 1 1 (fun p => (simple_census p).2.2.2.1.symm),
    decode P cornerOfHand 0 0 0 1 0 (fun p => (simple_census p).2.2.2.2.symm)]
  omega

#print axioms stock_iff

end CubeGeometry.Census
