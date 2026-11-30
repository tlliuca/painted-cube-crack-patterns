import Aesop
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace CubeGeometry

abbrev XYZ (n : Nat) := Fin n × Fin n × Fin n
abbrev Side := XYZ 2
abbrev Cell := XYZ 3
abbrev Axis := Fin 3
abbrev Orient := Fin 6

def coord {n} (v : XYZ n) (d : Axis) : Fin n :=
  match d.val with | 0 => v.1 | 1 => v.2.1 | _ => v.2.2

/- The six orientations are the same ordered (long, medium, short) triples
   as in the numerical enumeration. -/
def axes (q : Orient) : Axis × Axis × Axis :=
  match q.val with
  | 0 => (0,1,2) | 1 => (0,2,1) | 2 => (1,2,0)
  | 3 => (1,0,2) | 4 => (2,0,1) | _ => (2,1,0)

def flip (s : Side) (a : Axis) : Side :=
  let f (d : Axis) := if d = a then (1 : Fin 2) - coord s d else coord s d
  (f 0, f 1, f 2)

/-- A brick records its orientation, long-axis side, medium-axis starting
coordinate (0..4), and short-axis coordinate (0..5). -/
abbrev Brick := Orient × Fin 2 × Fin 5 × Fin 6
/-- A local placement records its orientation, medium-axis start, and
short-axis coordinate. A start of 2 indicates a half crossing its medium face. -/
abbrev Fragment := Orient × Fin 3 × Fin 3

def embed (s : Side) (a : Fragment) : Brick :=
  let q := a.1
  let (l,w,t) := axes q
  let i := a.2.1.val
  let j := a.2.2.val
  (q, coord s l,
    Fin.ofNat 5 (if coord s w = 0 then i else 4-i),
    Fin.ofNat 6 (if coord s t = 0 then j else 5-j))

def home (p : Brick) : Side :=
  let (l,w,_) := axes p.1
  let side (a : Axis) : Fin 2 :=
    if a = l then p.2.1 else if a = w then (if p.2.2.1.val ≤ 2 then 0 else 1)
    else (if p.2.2.2.val ≤ 2 then 0 else 1)
  (side 0, side 1, side 2)

def cut (s : Side) (p : Brick) : Fragment :=
  let (_,w,t) := axes p.1
  let i := p.2.2.1.val
  let j := p.2.2.2.val
  (p.1, Fin.ofNat 3 (if coord s w = 0 then i else 4-i),
    Fin.ofNat 3 (if coord s t = 0 then j else 5-j))

def present (s : Side) (p : Brick) : Prop :=
  let (l,w,t) := axes p.1
  coord s l = p.2.1 ∧ (if coord s w = 0 then p.2.2.1.val ≤ 2 else 2 ≤ p.2.2.1.val) ∧
    (if coord s t = 0 then p.2.2.2.val ≤ 2 else 3 ≤ p.2.2.2.val)
instance (s p) : Decidable (present s p) := by unfold present; dsimp; infer_instance

def inward (s : Fin 2) (u : Fin 3) : Nat := if s = 0 then u.val else 5-u.val

def inBrick (p : Brick) (s : Side) (c : Cell) : Prop :=
  let (l,w,t) := axes p.1
  let g (d : Axis) := inward (coord s d) (coord c d)
  let low := 3*p.2.1.val
  low ≤ g l ∧ g l < low+3 ∧ p.2.2.1.val ≤ g w ∧ g w < p.2.2.1.val+2 ∧ g t = p.2.2.2.val

def inFragment (a : Fragment) (c : Cell) : Prop :=
  let (_,w,t) := axes a.1
  a.2.1.val ≤ (coord c w).val ∧ (coord c w).val < a.2.1.val+2 ∧ coord c t = a.2.2

set_option maxHeartbeats 0
set_option maxRecDepth 40000

private theorem onLong : ∀ (s start : Fin 2) (u : Fin 3),
    (3*start.val ≤ inward s u ∧ inward s u < 3*start.val+3) ↔ s = start := by decide +kernel

private theorem onMedium : ∀ (s : Fin 2) (i : Fin 5) (v : Fin 3),
    (i.val ≤ inward s v ∧ inward s v < i.val+2) ↔
    (if s=0 then i.val ≤ 2 else 2 ≤ i.val) ∧
    (Fin.ofNat 3 (if s=0 then i.val else 4-i.val)).val ≤ v.val ∧
    v.val < (Fin.ofNat 3 (if s=0 then i.val else 4-i.val)).val+2 := by decide +kernel

private theorem onShort : ∀ (s : Fin 2) (j : Fin 6) (v : Fin 3),
    inward s v = j.val ↔ (if s=0 then j.val ≤ 2 else 3 ≤ j.val) ∧
    v = Fin.ofNat 3 (if s=0 then j.val else 5-j.val) := by decide +kernel

theorem cells_split (p : Brick) (s : Side) (c : Cell) :
    inBrick p s c ↔ present s p ∧ inFragment (cut s p) c := by
  unfold inBrick present inFragment cut
  generalize axes p.1 = dirs
  obtain ⟨l,w,t⟩ := dirs
  dsimp only
  have h₁ := onLong (coord s l) p.2.1 (coord c l)
  have h₂ := onMedium (coord s w) p.2.2.1 (coord c w)
  have h₃ := onShort (coord s t) p.2.2.2 (coord c t)
  tauto

private theorem home_recovers : ∀ p : Brick, embed (home p) (cut (home p) p) = p := by simp only [Prod.forall]; decide +kernel
private theorem present_embed : ∀ s a, present s (embed s a) := by simp only [Prod.forall]; decide +kernel
private theorem cut_embed : ∀ s a, cut s (embed s a) = a := by simp only [Prod.forall]; decide +kernel
private theorem embed_cut : ∀ s p, present s p → embed s (cut s p) = p := by simp only [Prod.forall]; decide +kernel
private theorem home_embed : ∀ s a, home (embed s a) =
    if a.2.1.val=2 ∧ coord s (axes a.1).2.1 = 1 then flip s (axes a.1).2.1 else s := by simp only [Prod.forall]; decide +kernel
private theorem cross_embed : ∀ s a, a.2.1.val=2 →
    embed (flip s (axes a.1).2.1) a = embed s a := by simp only [Prod.forall]; decide +kernel

def restrict (P : Brick → Prop) (s : Side) (a : Fragment) := P (embed s a)
def glue (A : Side → Fragment → Prop) (p : Brick) := A (home p) (cut (home p) p)
def Matched (A : Side → Fragment → Prop) := ∀ s a, a.2.1.val=2 →
  (A s a ↔ A (flip s (axes a.1).2.1) a)
def GlobalCover (P : Brick → Prop) := ∀ s c, ∃! p, P p ∧ inBrick p s c
def LocalCover (A : Side → Fragment → Prop) := ∀ s c, ∃! a, A s a ∧ inFragment a c

theorem glued_restriction (P) : glue (restrict P) = P := by
  funext p
  simp only [glue, restrict, home_recovers]

theorem restriction_matched (P) : Matched (restrict P) := by
  intro s a ha
  simp only [restrict, cross_embed s a ha]

theorem restricted_gluing (A) (h : Matched A) : restrict (glue A) = A := by
  funext s a
  unfold restrict glue
  rw [home_embed]
  split
  · rename_i hc
    rw [← cross_embed s a hc.1, cut_embed]
    exact propext (h s a hc.1).symm
  · rw [cut_embed]

theorem cover_iff_local_restriction (P) : GlobalCover P ↔ LocalCover (restrict P) := by
  constructor
  · intro h s c
    obtain ⟨p,⟨hp,hc⟩,hu⟩ := h s c
    obtain ⟨hs,ht⟩ := (cells_split p s c).mp hc
    refine ⟨cut s p, ⟨by simpa only [restrict, embed_cut s p hs] using hp, ht⟩, ?_⟩
    intro a ha
    have hpa : embed s a = p := hu _ ⟨ha.1, (cells_split _ _ _).mpr
        ⟨present_embed s a, by simpa only [cut_embed] using ha.2⟩⟩
    rw [← hpa, cut_embed]
  · intro h s c
    obtain ⟨a,⟨ha,ht⟩,hu⟩ := h s c
    refine ⟨embed s a, ⟨ha, (cells_split _ _ _).mpr ⟨present_embed s a, by simpa only [cut_embed] using ht⟩⟩, ?_⟩
    intro p hp
    obtain ⟨hs,ht⟩ := (cells_split p s c).mp hp.2
    have eq := hu (cut s p) ⟨by simpa only [restrict, embed_cut s p hs] using hp.1, ht⟩
    rw [← eq, embed_cut s p hs]

/-- Restriction is a bijection between all global brick tilings anchored
at their painted ends and matched local exact covers of the eight octants. -/
def gluingEquiv : {P // GlobalCover P} ≃ {A // LocalCover A ∧ Matched A} where
  toFun P := ⟨restrict P.val, (cover_iff_local_restriction _).mp P.property, restriction_matched _⟩
  invFun A := ⟨glue A.val, (cover_iff_local_restriction _).mpr (by rw [restricted_gluing _ A.property.2]; exact A.property.1)⟩
  left_inv P := Subtype.ext (glued_restriction _)
  right_inv A := Subtype.ext (restricted_gluing _ A.property.2)


/-- The ordinary global cell at a reflected-octant coordinate. -/
def globalCell (v : Side × Cell) : XYZ 6 :=
  let f (d : Axis) := Fin.ofNat 6 (inward (coord v.1 d) (coord v.2 d))
  (f 0, f 1, f 2)

def splitCell (v : XYZ 6) : Side × Cell :=
  let s (d : Axis) : Fin 2 := if (coord v d).val < 3 then 0 else 1
  let c (d : Axis) := Fin.ofNat 3 (if s d = 0 then (coord v d).val else 5-(coord v d).val)
  ((s 0, s 1, s 2), (c 0, c 1, c 2))

def cellEquiv : (Side × Cell) ≃ XYZ 6 where
  toFun := globalCell
  invFun := splitCell
  left_inv := by simp only [Function.LeftInverse, Prod.forall]; decide +kernel
  right_inv := by simp only [Function.RightInverse, Function.LeftInverse, Prod.forall]; decide +kernel

def allSides : List Side :=
  (List.finRange 2).flatMap fun x => (List.finRange 2).flatMap fun y =>
    (List.finRange 2).map fun z => (x,y,z)

def localShort (a : Fragment) : Nat := if a.2.2.val=0 then (if a.2.1.val=2 then 1 else 2) else 0

def highOdd (s : Side) : Bool := (s.1.val + s.2.1.val + s.2.2.val) % 2 == 1

def localHand (a : Fragment) : Bool :=
  let (l,w,_) := axes a.1
  w.val == (l.val+1)%3

def shortFace (p : Brick) : Nat := if p.2.2.2.val=0 ∨ p.2.2.2.val=5 then 1 else 0

def cornerOfHand (p : Brick) : Nat :=
  let (l,w,_) := axes p.1
  if (p.2.2.1.val=0 ∨ p.2.2.1.val=4) ∧
    (p.2.2.2.val=0 ∨ p.2.2.2.val=5) ∧
    (highOdd (home p) != (w.val == (l.val+1)%3)) then 1 else 0

def countedHand (s : Side) (a : Fragment) : Nat :=
  if a.2.1.val=0 ∧ a.2.2.val=0 ∧ (highOdd s != localHand a) then 1 else 0

theorem doubled_short_from_octants : ∀ p : Brick,
    (allSides.map fun s => if present s p then localShort (cut s p) else 0).sum = 2*shortFace p := by
  simp only [Prod.forall]; decide +kernel

theorem handed_corners_from_octants : ∀ p : Brick,
    (allSides.map fun s => if present s p then countedHand s (cut s p) else 0).sum = cornerOfHand p := by
  simp only [Prod.forall]; decide +kernel

/-- A face request is indexed by its normal, its long direction, and its
transverse coordinate. Its three unit cells form a full row in that face. -/
def Requests (A : Side → Fragment → Prop) (s : Side) (w l : Axis) (j : Fin 3) : Prop :=
  ∃ q : Orient, (axes q).1=l ∧ (axes q).2.1=w ∧ A s (q,2,j)

private theorem axes_injective : ∀ q q' : Orient,
    (axes q).1 = (axes q').1 → (axes q).2.1 = (axes q').2.1 → q=q' := by decide +kernel

theorem matched_iff_face_requests (A) : Matched A ↔
    ∀ s w l j, Requests A s w l j ↔ Requests A (flip s w) w l j := by
  constructor
  · intro hm s w l j
    constructor <;> rintro ⟨q,hl,hw,h⟩
    · refine ⟨q,hl,hw,?_⟩
      simpa only [hw] using (hm s (q,2,j) rfl).mp h
    · refine ⟨q,hl,hw,?_⟩
      apply (hm s (q,2,j) rfl).mpr
      simpa only [hw] using h
  · intro h s a ha
    obtain ⟨q,i,j⟩ := a
    have hi : i = 2 := Fin.ext ha
    subst i
    let w := (axes q).2.1
    let l := (axes q).1
    have req (s') : Requests A s' w l j ↔ A s' (q,2,j) := by
      constructor
      · rintro ⟨q', h₁,h₂,hm⟩
        have eq := axes_injective q' q h₁ h₂
        simpa only [eq] using hm
      · intro hv; exact ⟨q,rfl,rfl,hv⟩
    exact (req s).symm.trans ((h s w l j).trans (req _))


open scoped BigOperators

private theorem weighted_cut (s : Side) (P : Brick → Prop) [DecidablePred P] (f : Fragment → Nat) :
    (∑ a : Fragment, if P (embed s a) then f a else 0) =
      ∑ p : Brick, if present s p then (if P p then f (cut s p) else 0) else 0 := by
  conv_rhs => rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun a _ => embed s a)
  · intro a _
    simp [present_embed]
  · intro a _ b _ h
    simpa only [cut_embed] using congrArg (cut s) h
  · intro p hp
    exact ⟨cut s p, Finset.mem_univ _, embed_cut s p (Finset.mem_filter.mp hp).2⟩
  · intro a _
    simp only [cut_embed]

private theorem doubled_short_sum : ∀ p : Brick,
    (∑ s : Side, if present s p then localShort (cut s p) else 0) = 2 * shortFace p := by
  simp only [Prod.forall]; decide +kernel

private theorem handed_corner_sum : ∀ p : Brick,
    (∑ s : Side, if present s p then countedHand s (cut s p) else 0) = cornerOfHand p := by
  simp only [Prod.forall]; decide +kernel

theorem score_restriction (P : Brick → Prop) [DecidablePred P] (f : Side → Fragment → Nat) :
    (∑ s : Side, ∑ a : Fragment, if P (embed s a) then f s a else 0) =
      ∑ p : Brick, if P p then ∑ s : Side, if present s p then f s (cut s p) else 0 else 0 := by
  simp_rw [weighted_cut]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : P p <;> simp [hp]

theorem total_short_restriction (P : Brick → Prop) [DecidablePred P] :
    (∑ s : Side, ∑ a : Fragment, if P (embed s a) then localShort a else 0) =
      2 * ∑ p : Brick, if P p then shortFace p else 0 := by
  rw [score_restriction P (fun _ a => localShort a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : P p <;> simp [hp,doubled_short_sum]

theorem total_hand_restriction (P : Brick → Prop) [DecidablePred P] :
    (∑ s : Side, ∑ a : Fragment, if P (embed s a) then countedHand s a else 0) =
      ∑ p : Brick, if P p then cornerOfHand p else 0 := by
  simp only [score_restriction, handed_corner_sum]

theorem outer_corner : ∀ a : Fragment, inFragment a (0,0,0) ↔ a.2.1=0 ∧ a.2.2=0 := by
  simp only [Prod.forall]
  unfold inFragment
  decide +kernel

theorem unique_outer_corner (A) (h : LocalCover A) (s : Side) :
    ∃! a : Fragment, A s a ∧ (a.2.1 = 0 ∧ a.2.2 = 0) := by
  simpa only [outer_corner] using h s (0,0,0)


def GlobalInventory (P : Brick → Prop) : Prop := by
  classical
  exact (∑ p : Brick, if P p then shortFace p else 0) = 12 ∧
    (∑ p : Brick, if P p then cornerOfHand p else 0) = 4

def LocalInventory (A : Side → Fragment → Prop) : Prop := by
  classical
  exact (∑ s : Side, ∑ a : Fragment, if A s a then localShort a else 0) = 24 ∧
    (∑ s : Side, ∑ a : Fragment, if A s a then countedHand s a else 0) = 4

theorem inventory_iff (P : Brick → Prop) : GlobalInventory P ↔ LocalInventory (restrict P) := by
  classical
  unfold GlobalInventory LocalInventory restrict
  rw [total_short_restriction, total_hand_restriction]
  omega

/-- A bijection between physical integral placements satisfying the painted
inventory and the scored, compatible octant assignments used in the count. -/
def paintedGluingEquiv :
    {P // GlobalCover P ∧ GlobalInventory P} ≃
      {A // LocalCover A ∧ Matched A ∧ LocalInventory A} where
  toFun P := ⟨restrict P.val, (cover_iff_local_restriction _).mp P.property.1,
    restriction_matched _, (inventory_iff _).mp P.property.2⟩
  invFun A := ⟨glue A.val,
    (cover_iff_local_restriction _).mpr (by rw [restricted_gluing _ A.property.2.1]; exact A.property.1),
    (inventory_iff _).mpr (by rw [restricted_gluing _ A.property.2.1]; exact A.property.2.2)⟩
  left_inv P := Subtype.ext (glued_restriction _)
  right_inv A := Subtype.ext (restricted_gluing _ A.property.2.1)



end CubeGeometry