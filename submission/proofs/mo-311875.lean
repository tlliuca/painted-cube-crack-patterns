import OMAStatements.S_mo_311875
import Mathlib

/-!
# Painted cube crack patterns

Credit: @tlliuca, with OpenAI Codex (gpt-6.2-astra).
Allen O'Hara posed the original question at https://mathoverflow.net/questions/311875.
Rotations of the full cube count separately. Proof and certificate code are
provided under Apache-2.0. Each enumeration checkpoint is verified by Lean.
-/

/- Global brick geometry and octant gluing -/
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

/- A brick records its orientation, long-axis side, medium-axis starting
coordinate (0..4), and short-axis coordinate (0..5). -/
abbrev Brick := Orient × Fin 2 × Fin 5 × Fin 6
/- A local placement records its orientation, medium-axis start, and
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


set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem onLong : ∀ (s start : Fin 2) (u : Fin 3),
    (3*start.val ≤ inward s u ∧ inward s u < 3*start.val+3) ↔ s = start := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem onMedium : ∀ (s : Fin 2) (i : Fin 5) (v : Fin 3),
    (i.val ≤ inward s v ∧ inward s v < i.val+2) ↔
    (if s=0 then i.val ≤ 2 else 2 ≤ i.val) ∧
    (Fin.ofNat 3 (if s=0 then i.val else 4-i.val)).val ≤ v.val ∧
    v.val < (Fin.ofNat 3 (if s=0 then i.val else 4-i.val)).val+2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem onShort : ∀ (s : Fin 2) (j : Fin 6) (v : Fin 3),
    inward s v = j.val ↔ (if s=0 then j.val ≤ 2 else 3 ≤ j.val) ∧
    v = Fin.ofNat 3 (if s=0 then j.val else 5-j.val) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem home_recovers : ∀ p : Brick, embed (home p) (cut (home p) p) = p := by simp only [Prod.forall]; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem present_embed : ∀ s a, present s (embed s a) := by simp only [Prod.forall]; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem cut_embed : ∀ s a, cut s (embed s a) = a := by simp only [Prod.forall]; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem embed_cut : ∀ s p, present s p → embed s (cut s p) = p := by simp only [Prod.forall]; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem home_embed : ∀ s a, home (embed s a) =
    if a.2.1.val=2 ∧ coord s (axes a.1).2.1 = 1 then flip s (axes a.1).2.1 else s := by simp only [Prod.forall]; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem cross_embed : ∀ s a, a.2.1.val=2 →
    embed (flip s (axes a.1).2.1) a = embed s a := by simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def restrict (P : Brick → Prop) (s : Side) (a : Fragment) := P (embed s a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def glue (A : Side → Fragment → Prop) (p : Brick) := A (home p) (cut (home p) p)
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def Matched (A : Side → Fragment → Prop) := ∀ s a, a.2.1.val=2 →
  (A s a ↔ A (flip s (axes a.1).2.1) a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def GlobalCover (P : Brick → Prop) := ∀ s c, ∃! p, P p ∧ inBrick p s c
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def LocalCover (A : Side → Fragment → Prop) := ∀ s c, ∃! a, A s a ∧ inFragment a c

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem glued_restriction (P) : glue (restrict P) = P := by
  funext p
  simp only [glue, restrict, home_recovers]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem restriction_matched (P) : Matched (restrict P) := by
  intro s a ha
  simp only [restrict, cross_embed s a ha]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem restricted_gluing (A) (h : Matched A) : restrict (glue A) = A := by
  funext s a
  unfold restrict glue
  rw [home_embed]
  split
  · rename_i hc
    rw [← cross_embed s a hc.1, cut_embed]
    exact propext (h s a hc.1).symm
  · rw [cut_embed]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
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

/- Restriction is a bijection between all global brick tilings anchored
at their painted ends and matched local exact covers of the eight octants. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def gluingEquiv : {P // GlobalCover P} ≃ {A // LocalCover A ∧ Matched A} where
  toFun P := ⟨restrict P.val, (cover_iff_local_restriction _).mp P.property, restriction_matched _⟩
  invFun A := ⟨glue A.val, (cover_iff_local_restriction _).mpr (by rw [restricted_gluing _ A.property.2]; exact A.property.1)⟩
  left_inv P := Subtype.ext (glued_restriction _)
  right_inv A := Subtype.ext (restricted_gluing _ A.property.2)


/- The ordinary global cell at a reflected-octant coordinate. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def globalCell (v : Side × Cell) : XYZ 6 :=
  let f (d : Axis) := Fin.ofNat 6 (inward (coord v.1 d) (coord v.2 d))
  (f 0, f 1, f 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def splitCell (v : XYZ 6) : Side × Cell :=
  let s (d : Axis) : Fin 2 := if (coord v d).val < 3 then 0 else 1
  let c (d : Axis) := Fin.ofNat 3 (if s d = 0 then (coord v d).val else 5-(coord v d).val)
  ((s 0, s 1, s 2), (c 0, c 1, c 2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def cellEquiv : (Side × Cell) ≃ XYZ 6 where
  toFun := globalCell
  invFun := splitCell
  left_inv := by simp only [Function.LeftInverse, Prod.forall]; decide +kernel
  right_inv := by simp only [Function.RightInverse, Function.LeftInverse, Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def allSides : List Side :=
  (List.finRange 2).flatMap fun x => (List.finRange 2).flatMap fun y =>
    (List.finRange 2).map fun z => (x,y,z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def localShort (a : Fragment) : Nat := if a.2.2.val=0 then (if a.2.1.val=2 then 1 else 2) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def highOdd (s : Side) : Bool := (s.1.val + s.2.1.val + s.2.2.val) % 2 == 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def localHand (a : Fragment) : Bool :=
  let (l,w,_) := axes a.1
  w.val == (l.val+1)%3

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def shortFace (p : Brick) : Nat := if p.2.2.2.val=0 ∨ p.2.2.2.val=5 then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def cornerOfHand (p : Brick) : Nat :=
  let (l,w,_) := axes p.1
  if (p.2.2.1.val=0 ∨ p.2.2.1.val=4) ∧
    (p.2.2.2.val=0 ∨ p.2.2.2.val=5) ∧
    (highOdd (home p) != (w.val == (l.val+1)%3)) then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def countedHand (s : Side) (a : Fragment) : Nat :=
  if a.2.1.val=0 ∧ a.2.2.val=0 ∧ (highOdd s != localHand a) then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem doubled_short_from_octants : ∀ p : Brick,
    (allSides.map fun s => if present s p then localShort (cut s p) else 0).sum = 2*shortFace p := by
  simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem handed_corners_from_octants : ∀ p : Brick,
    (allSides.map fun s => if present s p then countedHand s (cut s p) else 0).sum = cornerOfHand p := by
  simp only [Prod.forall]; decide +kernel

/- A face request is indexed by its normal, its long direction, and its
transverse coordinate. Its three unit cells form a full row in that face. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def Requests (A : Side → Fragment → Prop) (s : Side) (w l : Axis) (j : Fin 3) : Prop :=
  ∃ q : Orient, (axes q).1=l ∧ (axes q).2.1=w ∧ A s (q,2,j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem axes_injective : ∀ q q' : Orient,
    (axes q).1 = (axes q').1 → (axes q).2.1 = (axes q').2.1 → q=q' := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem doubled_short_sum : ∀ p : Brick,
    (∑ s : Side, if present s p then localShort (cut s p) else 0) = 2 * shortFace p := by
  simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem handed_corner_sum : ∀ p : Brick,
    (∑ s : Side, if present s p then countedHand s (cut s p) else 0) = cornerOfHand p := by
  simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem score_restriction (P : Brick → Prop) [DecidablePred P] (f : Side → Fragment → Nat) :
    (∑ s : Side, ∑ a : Fragment, if P (embed s a) then f s a else 0) =
      ∑ p : Brick, if P p then ∑ s : Side, if present s p then f s (cut s p) else 0 else 0 := by
  simp_rw [weighted_cut]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : P p <;> simp [hp]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem total_short_restriction (P : Brick → Prop) [DecidablePred P] :
    (∑ s : Side, ∑ a : Fragment, if P (embed s a) then localShort a else 0) =
      2 * ∑ p : Brick, if P p then shortFace p else 0 := by
  rw [score_restriction P (fun _ a => localShort a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : P p <;> simp [hp,doubled_short_sum]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem total_hand_restriction (P : Brick → Prop) [DecidablePred P] :
    (∑ s : Side, ∑ a : Fragment, if P (embed s a) then countedHand s a else 0) =
      ∑ p : Brick, if P p then cornerOfHand p else 0 := by
  simp only [score_restriction, handed_corner_sum]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem outer_corner : ∀ a : Fragment, inFragment a (0,0,0) ↔ a.2.1=0 ∧ a.2.2=0 := by
  simp only [Prod.forall]
  unfold inFragment
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem unique_outer_corner (A) (h : LocalCover A) (s : Side) :
    ∃! a : Fragment, A s a ∧ (a.2.1 = 0 ∧ a.2.2 = 0) := by
  simpa only [outer_corner] using h s (0,0,0)


set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def GlobalInventory (P : Brick → Prop) : Prop := by
  classical
  exact (∑ p : Brick, if P p then shortFace p else 0) = 12 ∧
    (∑ p : Brick, if P p then cornerOfHand p else 0) = 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
def LocalInventory (A : Side → Fragment → Prop) : Prop := by
  classical
  exact (∑ s : Side, ∑ a : Fragment, if A s a then localShort a else 0) = 24 ∧
    (∑ s : Side, ∑ a : Fragment, if A s a then countedHand s a else 0) = 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem inventory_iff (P : Brick → Prop) : GlobalInventory P ↔ LocalInventory (restrict P) := by
  classical
  unfold GlobalInventory LocalInventory restrict
  rw [total_short_restriction, total_hand_restriction]
  omega

/- A bijection between physical integral placements satisfying the painted
inventory and the scored, compatible octant assignments used in the count. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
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

/- Exhaustive local configurations -/
/- Geometry and gluing for unlabeled 1×2×3 brick placements in the 6-cube. -/






namespace PaintedCube.Enumerate

variable {α β : Type} [DecidableEq α] [LinearOrder β]
variable (pieces : Finset α) (cells : α → Finset β)

/- A selection of pieces exactly covers all cells of a region. -/
def Valid (region : Finset β) (selected : Finset α) : Prop :=
  selected ⊆ pieces ∧ (∀ p ∈ selected, cells p ⊆ region) ∧
    ∀ x ∈ region, ∃! p, p ∈ selected ∧ x ∈ cells p

/- Choose the least uncovered cell and branch on its covering piece. -/
def enumerate : ℕ → Finset β → Finset (Finset α)
  | 0, region => if region = ∅ then {∅} else ∅
  | n+1, region =>
    if h : region.Nonempty then
      (pieces.filter fun p => region.min' h ∈ cells p ∧ cells p ⊆ region).biUnion fun p =>
        (enumerate n (region \ cells p)).image (insert p)
    else {∅}

private theorem valid_empty (nonempty : ∀ p ∈ pieces, (cells p).Nonempty) (t : Finset α) :
    Valid pieces cells ∅ t ↔ t = ∅ := by
  constructor
  · rintro ⟨hs, hc, _⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨x,hx⟩ := nonempty p (hs hp)
    exact Finset.notMem_empty x (hc p hp hx)
  · rintro rfl
    simp [Valid]

private theorem valid_insert {r d : Finset β} {p : α} {t : Finset α}
    (hd : d = cells p) (hp : p ∈ pieces) (hsub : d ⊆ r)
    (ht : Valid pieces cells (r \ d) t) : Valid pieces cells r (insert p t) := by
  subst d
  obtain ⟨ha,hb,hc⟩ := ht
  refine ⟨Finset.insert_subset hp ha, ?_, ?_⟩
  · intro q hq x hx
    rcases Finset.mem_insert.mp hq with rfl|ht
    · exact hsub hx
    · exact (Finset.mem_sdiff.mp (hb _ ht hx)).1
  · intro x hx
    by_cases hd : x ∈ cells p
    · refine ⟨p, ⟨Finset.mem_insert_self _ _, hd⟩, ?_⟩
      rintro q ⟨hq,hxq⟩
      rcases Finset.mem_insert.mp hq with eq|hq
      · exact eq
      · exact ((Finset.mem_sdiff.mp (hb _ hq hxq)).2 hd).elim
    · obtain ⟨q,⟨hq,hxq⟩,hu⟩ := hc x (Finset.mem_sdiff.mpr ⟨hx,hd⟩)
      refine ⟨q, ⟨Finset.mem_insert_of_mem hq,hxq⟩, ?_⟩
      rintro a ⟨ha,hxa⟩
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (hd hxa).elim
      · exact hu a ⟨ha,hxa⟩

private theorem valid_erase {r : Finset β} {p : α} {t : Finset α}
    (ht : Valid pieces cells r t) (hp : p ∈ t) :
    Valid pieces cells (r \ cells p) (t.erase p) := by
  obtain ⟨ha,hb,hc⟩ := ht
  refine ⟨(Finset.erase_subset _ _).trans ha, ?_, ?_⟩
  · intro q hq x hx
    obtain ⟨hn,hqt⟩ := Finset.mem_erase.mp hq
    have hxr := hb _ hqt hx
    refine Finset.mem_sdiff.mpr ⟨hxr, ?_⟩
    intro hxp
    obtain ⟨u,_,hu⟩ := hc x hxr
    exact hn ((hu _ ⟨hqt,hx⟩).trans (hu _ ⟨hp,hxp⟩).symm)
  · intro x hx
    obtain ⟨hxr,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨q,⟨hq,hxq⟩,hu⟩ := hc x hxr
    refine ⟨q, ⟨Finset.mem_erase.mpr ⟨?_,hq⟩, hxq⟩, ?_⟩
    · rintro rfl
      exact hn hxq
    · rintro a ⟨ha,hxa⟩
      exact hu a ⟨Finset.mem_of_mem_erase ha,hxa⟩

theorem mem_enumerate (nonempty : ∀ p ∈ pieces, (cells p).Nonempty)
    (fuel : ℕ) (r : Finset β) (t : Finset α) (hf : r.card ≤ fuel) :
    t ∈ enumerate pieces cells fuel r ↔ Valid pieces cells r t := by
  induction fuel generalizing r t with
  | zero =>
    have hr : r = ∅ := Finset.card_eq_zero.mp (by omega)
    subst r
    simp [enumerate, valid_empty pieces cells nonempty]
  | succ n ih =>
    by_cases hr : r.Nonempty
    · rw [enumerate, dif_pos hr, Finset.mem_biUnion]
      let x := r.min' hr
      have hx : x ∈ r := r.min'_mem hr
      have bound : ∀ p, x ∈ cells p → (r \ cells p).card ≤ n := by
        intro p hp
        have hlt : (r \ cells p).card < r.card := Finset.card_lt_card <|
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
            intro eq
            have hmem : x ∈ r \ cells p := eq.symm ▸ hx
            exact (Finset.mem_sdiff.mp hmem).2 hp⟩
        omega
      constructor
      · rintro ⟨p,hp,hmem⟩
        obtain ⟨hp,ht,hsub⟩ := Finset.mem_filter.mp hp
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmem
        exact valid_insert pieces cells rfl hp hsub ((ih _ _ (bound p ht)).mp hu)
      · intro ht
        obtain ⟨p,⟨hp,hxp⟩,_⟩ := ht.2.2 x hx
        exact ⟨p,Finset.mem_filter.mpr ⟨ht.1 hp,hxp,ht.2.1 p hp⟩,
          Finset.mem_image.mpr ⟨t.erase p,(ih _ _ (bound p hxp)).mpr (valid_erase pieces cells ht hp),
            Finset.insert_erase hp⟩⟩
    · have h0 : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
      subst r
      simp [enumerate, valid_empty pieces cells nonempty]

end PaintedCube.Enumerate


namespace PaintedCube.Enumerate

variable {α β : Type} [DecidableEq α] [LinearOrder β]
variable (pieces : List α) (shape : α → List β)

/- Search lists retain a concrete order for evaluation by Lean's kernel. -/
def lists : Nat → List β → List (List α)
  | _, [] => [[]]
  | 0, _::_ => []
  | n+1, x::xs =>
    (pieces.filter (fun p => (shape p).contains x && (shape p).all ((x::xs).contains ·))).flatMap
      fun p => (lists n (xs.filter fun c => !(shape p).contains c)).map (p :: ·)

theorem lists_iff (nonempty : ∀ p ∈ pieces, (shape p).toFinset.Nonempty)
    (n : Nat) (r : List β) (t : Finset α) (budget : r.length ≤ n) :
    (∃ l ∈ lists pieces shape n r, l.toFinset = t) ↔
      Valid pieces.toFinset (fun p => (shape p).toFinset) r.toFinset t := by
  have hn : ∀ p ∈ pieces.toFinset, (shape p).toFinset.Nonempty := by simpa using nonempty
  induction n generalizing r t with
  | zero =>
    have he : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    simp [lists, valid_empty _ _ hn, eq_comm]
  | succ n ih =>
    cases r with
    | nil => simp [lists, valid_empty _ _ hn, eq_comm]
    | cons x xs =>
      let rest (p : α) := xs.filter fun c => !(shape p).contains c
      have hr (p : α) (hp : x ∈ shape p) :
          (rest p).toFinset = (x::xs).toFinset \ (shape p).toFinset := by
        ext c
        simp [rest]
        aesop
      have hbound (p : α) : (rest p).length ≤ n := by
        have h := List.length_filter_le (fun c => !(shape p).contains c) xs
        simp only [List.length_cons] at budget
        dsimp [rest]
        omega
      constructor
      · rintro ⟨l,hl,rfl⟩
        simp only [lists, List.mem_flatMap, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
          List.all_eq_true, List.mem_map] at hl
        obtain ⟨p,⟨hP,hx,hside⟩,u,hu,rfl⟩ := hl
        have hsub : (shape p).toFinset ⊆ (x::xs).toFinset := by intro q hq; exact List.mem_toFinset.mpr (hside q (List.mem_toFinset.mp hq))
        have hvalid := (ih (rest p) u.toFinset (hbound p)).mp ⟨u,hu,rfl⟩
        rw [hr p hx] at hvalid
        simpa using valid_insert pieces.toFinset (fun p => (shape p).toFinset) rfl
          (List.mem_toFinset.mpr hP) hsub hvalid
      · intro ht
        obtain ⟨p,⟨hp,hx⟩,_⟩ := ht.2.2 x (by simp)
        have hside := ht.2.1 p hp
        have hvalid := valid_erase pieces.toFinset (fun p => (shape p).toFinset) ht hp
        have hx' : x ∈ shape p := by simpa using hx
        rw [← hr p hx'] at hvalid
        obtain ⟨u,hu,he⟩ := (ih (rest p) (t.erase p) (hbound p)).mpr hvalid
        refine ⟨p::u, ?_, ?_⟩
        · simp only [lists,List.mem_flatMap,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,
            List.all_eq_true,List.mem_map]
          refine ⟨p,⟨by simpa using ht.1 hp,hx',?_⟩,u,hu,rfl⟩
          intro q hq; exact List.mem_toFinset.mp (hside (List.mem_toFinset.mpr hq))
        · simpa [he] using Finset.insert_erase hp

end PaintedCube.Enumerate



namespace PaintedCube.LocalConfigurations

open CubeGeometry
def decodeCell (i : Fin 27) : Cell :=
  (Fin.ofNat 3 i.val, Fin.ofNat 3 (i.val / 3), Fin.ofNat 3 (i.val / 9))

def encodeCell (c : Cell) : Fin 27 :=
  Fin.ofNat 27 (c.1.val + 3*c.2.1.val + 9*c.2.2.val)

theorem decode_encode : ∀ c : Cell, decodeCell (encodeCell c) = c := by simp only [Prod.forall]; decide +kernel

instance (p : Fragment) (c : Cell) : Decidable (inFragment p c) := by
  unfold inFragment
  dsimp
  infer_instance

def shape (p : Fragment) : Finset (Fin 27) :=
  Finset.univ.filter fun i => inFragment p (decodeCell i)

private theorem shape_nonempty : ∀ p : Fragment, (shape p).Nonempty := by
  decide +kernel

def patterns : Finset (Finset Fragment) :=
  Enumerate.enumerate Finset.univ shape 27 Finset.univ

theorem mem_patterns (sel : Finset Fragment) :
    sel ∈ patterns ↔ ∀ c : Cell, ∃! f : Fragment, f ∈ sel ∧ inFragment f c := by
  rw [patterns, Enumerate.mem_enumerate _ _ (fun p _ => shape_nonempty p) _ _ _ (by decide)]
  unfold Enumerate.Valid
  constructor
  · intro h c
    simpa [shape, decode_encode] using h.2.2 (encodeCell c) (by simp)
  · intro h
    refine ⟨Finset.subset_univ _, fun _ _ => Finset.subset_univ _, ?_⟩
    intro i _
    simpa [shape] using h (decodeCell i)



end PaintedCube.LocalConfigurations
namespace PaintedCube.LocalConfigurations

open CubeGeometry

def faceBit (p : Fragment) (d : Nat) : Nat :=
  let (l,w,t) := axes p.1
  if w.val = d ∧ p.2.1.val = 2 then 2 ^ (p.2.2.val + (if l.val > t.val then 3 else 0)) else 0

def packedFace (raw : Nat) : Nat := if raw < 8 then raw else 7 + raw / 8

def rawFace (A : Finset Fragment) (d : Nat) : Nat := ∑ p ∈ A, faceBit p d

def signature (A : Finset Fragment) : Nat :=
  let x := packedFace (rawFace A 0)
  let y := packedFace (rawFace A 1)
  let z := packedFace (rawFace A 2)
  let s := ∑ p ∈ A, localShort p
  let h := ∑ p ∈ A, countedHand (0,0,0) p
  x + 15*(y + 15*(z + 15*(s+6*h)))

end PaintedCube.LocalConfigurations
namespace PaintedCube.LocalConfigurations
open CubeGeometry

def fragmentList : List Fragment :=
  (List.finRange 6).flatMap fun q => (List.finRange 3).flatMap fun i =>
    (List.finRange 3).map fun j => (q,i,j)

def shapeList (p : Fragment) : List (Fin 27) :=
  (List.finRange 27).filter fun c => decide (inFragment p (decodeCell c))

def selections : List (List Fragment) :=
  Enumerate.lists fragmentList shapeList 27 (List.finRange 27)

theorem all_fragments (p : Fragment) : p ∈ fragmentList := by
  rcases p with ⟨q,i,j⟩; simp [fragmentList]

theorem footprint (p : Fragment) : (shapeList p).toFinset = shape p := by
  ext c
  simp [shapeList, shape]

theorem covers_iff (t : Finset Fragment) :
    (∃ l ∈ selections, l.toFinset = t) ↔
    ∀ c : Cell, ∃! f : Fragment, f ∈ t ∧ inFragment f c := by
  have hh : ∀ p ∈ fragmentList, (shapeList p).toFinset.Nonempty :=
    fun p _ => footprint p ▸ shape_nonempty p
  have hu : fragmentList.toFinset = Finset.univ := by ext; simp [all_fragments]
  rw [selections, Enumerate.lists_iff _ _ hh _ _ _ (by simp)]
  rw [← mem_patterns, patterns, Enumerate.mem_enumerate _ _ (fun p _ => shape_nonempty p) _ _ _ (by decide)]
  simp only [hu, footprint]
  have hfull : (List.finRange 27).toFinset = Finset.univ := by ext; simp
  rw [hfull]

def signatureOfList (a : List Fragment) : Nat :=
  let face := fun d => packedFace ((a.map fun p => faceBit p d).sum)
  let s := (a.map localShort).sum
  let h := (a.map (countedHand (0,0,0))).sum
  face 0 + 15*(face 1 + 15*(face 2 + 15*(s+6*h)))

def maskOfList (a : List Fragment) : Nat :=
  (a.map fun p => 2 ^ (9*p.1.val + 3*p.2.1.val + p.2.2.val)).sum

def entries : List (Nat × Nat) := selections.map fun a => (maskOfList a, signatureOfList a)
def referenceLists : List (List CubeGeometry.Fragment) := [[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(0,0,2),(0,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(0,0,2),(1,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(1,2,0),(0,1,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(1,2,0),(1,2,1),(0,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(1,2,0),(1,2,1),(1,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(2,2,0),(2,2,1),(2,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(2,2,0),(2,2,1),(3,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(2,2,0),(3,1,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(3,0,2),(2,2,2)],[(0,0,0),(0,2,0),(0,0,1),(0,2,1),(3,0,2),(3,2,2)],[(0,0,0),(0,2,0),(0,0,1),(1,1,2),(0,0,2)],[(0,0,0),(0,2,0),(0,0,1),(1,1,2),(1,2,0),(1,2,1)],[(0,0,0),(0,2,0),(1,1,0),(0,1,1),(0,1,2)],[(0,0,0),(0,2,0),(1,1,0),(0,1,1),(1,2,1),(0,2,2)],[(0,0,0),(0,2,0),(1,1,0),(0,1,1),(1,2,1),(1,2,2)],[(0,0,0),(0,2,0),(1,1,0),(1,1,1),(0,2,1),(0,2,2)],[(0,0,0),(0,2,0),(1,1,0),(1,1,1),(0,2,1),(1,2,2)],[(0,0,0),(0,2,0),(1,1,0),(1,1,1),(1,1,2)],[(0,0,0),(0,2,0),(2,1,0),(2,1,1),(2,1,2)],[(0,0,0),(0,2,0),(2,1,0),(2,1,1),(3,2,1),(2,2,2)],[(0,0,0),(0,2,0),(2,1,0),(2,1,1),(3,2,1),(3,2,2)],[(0,0,0),(0,2,0),(2,1,0),(3,1,1),(2,2,1),(2,2,2)],[(0,0,0),(0,2,0),(2,1,0),(3,1,1),(2,2,1),(3,2,2)],[(0,0,0),(0,2,0),(2,1,0),(3,1,1),(3,1,2)],[(0,0,0),(0,2,0),(3,0,1),(2,1,2),(2,2,0),(2,2,1)],[(0,0,0),(0,2,0),(3,0,1),(2,1,2),(3,0,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(0,0,2),(0,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(0,0,2),(1,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(1,2,0),(0,1,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(1,2,0),(1,2,1),(0,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(1,2,0),(1,2,1),(1,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(2,2,0),(2,2,1),(2,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(2,2,0),(2,2,1),(3,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(2,2,0),(3,1,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(3,0,2),(2,2,2)],[(0,0,0),(0,2,0),(3,0,1),(3,2,1),(3,0,2),(3,2,2)],[(0,0,0),(1,0,2),(0,0,1),(0,0,2),(0,2,2)],[(0,0,0),(1,0,2),(0,0,1),(0,0,2),(1,2,2)],[(0,0,0),(1,0,2),(0,0,1),(1,2,0),(0,1,2)],[(0,0,0),(1,0,2),(0,0,1),(1,2,0),(1,2,1),(0,2,2)],[(0,0,0),(1,0,2),(0,0,1),(1,2,0),(1,2,1),(1,2,2)],[(0,0,0),(1,0,2),(0,0,1),(2,2,0),(2,2,1),(2,2,2)],[(0,0,0),(1,0,2),(0,0,1),(2,2,0),(2,2,1),(3,2,2)],[(0,0,0),(1,0,2),(0,0,1),(2,2,0),(3,1,2)],[(0,0,0),(1,0,2),(0,0,1),(3,0,2),(2,2,2)],[(0,0,0),(1,0,2),(0,0,1),(3,0,2),(3,2,2)],[(0,0,0),(1,0,2),(1,1,0),(1,1,1),(0,2,2)],[(0,0,0),(1,0,2),(1,1,0),(1,1,1),(1,2,2)],[(0,0,0),(4,0,2),(4,2,2),(0,0,1),(0,0,2)],[(0,0,0),(4,0,2),(4,2,2),(0,0,1),(1,2,0),(1,2,1)],[(0,0,0),(4,0,2),(4,2,2),(1,1,0),(1,1,1)],[(0,0,0),(4,0,2),(5,2,2),(0,0,1),(0,0,2)],[(0,0,0),(4,0,2),(5,2,2),(0,0,1),(1,2,0),(1,2,1)],[(0,0,0),(4,0,2),(5,2,2),(1,1,0),(1,1,1)],[(0,0,0),(5,2,0),(4,1,2),(0,0,1),(0,0,2)],[(0,0,0),(5,2,0),(4,1,2),(0,0,1),(1,2,0),(1,2,1)],[(0,0,0),(5,2,0),(4,1,2),(1,1,0),(1,1,1)],[(0,0,0),(5,2,0),(5,2,1),(4,2,2),(0,0,1),(0,0,2)],[(0,0,0),(5,2,0),(5,2,1),(4,2,2),(0,0,1),(1,2,0),(1,2,1)],[(0,0,0),(5,2,0),(5,2,1),(4,2,2),(1,1,0),(1,1,1)],[(0,0,0),(5,2,0),(5,2,1),(5,2,2),(0,0,1),(0,0,2)],[(0,0,0),(5,2,0),(5,2,1),(5,2,2),(0,0,1),(1,2,0),(1,2,1)],[(0,0,0),(5,2,0),(5,2,1),(5,2,2),(1,1,0),(1,1,1)],[(1,0,0),(0,1,0),(0,1,1),(0,0,2),(0,2,2)],[(1,0,0),(0,1,0),(0,1,1),(0,0,2),(1,2,2)],[(1,0,0),(0,1,0),(0,1,1),(1,2,0),(0,1,2)],[(1,0,0),(0,1,0),(0,1,1),(1,2,0),(1,2,1),(0,2,2)],[(1,0,0),(0,1,0),(0,1,1),(1,2,0),(1,2,1),(1,2,2)],[(1,0,0),(0,1,0),(0,1,1),(2,2,0),(2,2,1),(2,2,2)],[(1,0,0),(0,1,0),(0,1,1),(2,2,0),(2,2,1),(3,2,2)],[(1,0,0),(0,1,0),(0,1,1),(2,2,0),(3,1,2)],[(1,0,0),(0,1,0),(0,1,1),(3,0,2),(2,2,2)],[(1,0,0),(0,1,0),(0,1,1),(3,0,2),(3,2,2)],[(1,0,0),(0,1,0),(1,1,1),(0,2,1),(1,2,0),(0,2,2)],[(1,0,0),(0,1,0),(1,1,1),(0,2,1),(1,2,0),(1,2,2)],[(1,0,0),(0,1,0),(1,1,1),(1,1,2),(1,2,0)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(0,0,2),(0,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(0,0,2),(1,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(1,2,0),(0,1,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(1,2,0),(1,2,1),(0,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(1,2,0),(1,2,1),(1,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(2,2,0),(2,2,1),(2,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(2,2,0),(2,2,1),(3,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(2,2,0),(3,1,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(3,0,2),(2,2,2)],[(1,0,0),(1,0,1),(0,2,0),(0,2,1),(3,0,2),(3,2,2)],[(1,0,0),(1,0,1),(0,2,0),(1,1,2),(0,0,2)],[(1,0,0),(1,0,1),(0,2,0),(1,1,2),(1,2,0),(1,2,1)],[(1,0,0),(1,0,1),(1,0,2),(0,0,2),(0,2,2)],[(1,0,0),(1,0,1),(1,0,2),(0,0,2),(1,2,2)],[(1,0,0),(1,0,1),(1,0,2),(1,2,0),(0,1,2)],[(1,0,0),(1,0,1),(1,0,2),(1,2,0),(1,2,1),(0,2,2)],[(1,0,0),(1,0,1),(1,0,2),(1,2,0),(1,2,1),(1,2,2)],[(1,0,0),(1,0,1),(1,0,2),(2,2,0),(2,2,1),(2,2,2)],[(1,0,0),(1,0,1),(1,0,2),(2,2,0),(2,2,1),(3,2,2)],[(1,0,0),(1,0,1),(1,0,2),(2,2,0),(3,1,2)],[(1,0,0),(1,0,1),(1,0,2),(3,0,2),(2,2,2)],[(1,0,0),(1,0,1),(1,0,2),(3,0,2),(3,2,2)],[(1,0,0),(1,0,1),(4,0,2),(4,2,2),(0,0,2)],[(1,0,0),(1,0,1),(4,0,2),(4,2,2),(1,2,0),(1,2,1)],[(1,0,0),(1,0,1),(4,0,2),(5,2,2),(0,0,2)],[(1,0,0),(1,0,1),(4,0,2),(5,2,2),(1,2,0),(1,2,1)],[(1,0,0),(1,0,1),(5,2,0),(4,1,2),(0,0,2)],[(1,0,0),(1,0,1),(5,2,0),(4,1,2),(1,2,0),(1,2,1)],[(1,0,0),(1,0,1),(5,2,0),(5,2,1),(4,2,2),(0,0,2)],[(1,0,0),(1,0,1),(5,2,0),(5,2,1),(4,2,2),(1,2,0),(1,2,1)],[(1,0,0),(1,0,1),(5,2,0),(5,2,1),(5,2,2),(0,0,2)],[(1,0,0),(1,0,1),(5,2,0),(5,2,1),(5,2,2),(1,2,0),(1,2,1)],[(1,0,0),(4,0,1),(4,2,1),(0,2,0),(0,2,1),(1,2,0),(0,2,2)],[(1,0,0),(4,0,1),(4,2,1),(0,2,0),(0,2,1),(1,2,0),(1,2,2)],[(1,0,0),(4,0,1),(4,2,1),(0,2,0),(1,1,2),(1,2,0)],[(1,0,0),(4,0,1),(4,2,1),(1,0,2),(1,2,0),(0,2,2)],[(1,0,0),(4,0,1),(4,2,1),(1,0,2),(1,2,0),(1,2,2)],[(1,0,0),(4,0,1),(4,2,1),(4,0,2),(4,2,2),(1,2,0)],[(1,0,0),(4,0,1),(4,2,1),(4,0,2),(5,2,2),(1,2,0)],[(1,0,0),(4,0,1),(4,2,1),(5,2,0),(4,1,2),(1,2,0)],[(1,0,0),(4,0,1),(4,2,1),(5,2,0),(5,2,1),(4,2,2),(1,2,0)],[(1,0,0),(4,0,1),(4,2,1),(5,2,0),(5,2,1),(5,2,2),(1,2,0)],[(1,0,0),(4,0,1),(5,1,2),(4,0,2),(1,2,0)],[(1,0,0),(4,0,1),(5,1,2),(5,2,0),(5,2,1),(1,2,0)],[(1,0,0),(5,1,0),(4,1,1),(4,1,2),(1,2,0)],[(1,0,0),(5,1,0),(4,1,1),(5,2,1),(4,2,2),(1,2,0)],[(1,0,0),(5,1,0),(4,1,1),(5,2,1),(5,2,2),(1,2,0)],[(1,0,0),(5,1,0),(5,1,1),(4,2,1),(4,2,2),(1,2,0)],[(1,0,0),(5,1,0),(5,1,1),(4,2,1),(5,2,2),(1,2,0)],[(1,0,0),(5,1,0),(5,1,1),(5,1,2),(1,2,0)],[(2,0,0),(2,0,1),(2,0,2),(0,0,2),(0,2,2)],[(2,0,0),(2,0,1),(2,0,2),(0,0,2),(1,2,2)],[(2,0,0),(2,0,1),(2,0,2),(1,2,0),(0,1,2)],[(2,0,0),(2,0,1),(2,0,2),(1,2,0),(1,2,1),(0,2,2)],[(2,0,0),(2,0,1),(2,0,2),(1,2,0),(1,2,1),(1,2,2)],[(2,0,0),(2,0,1),(2,0,2),(2,2,0),(2,2,1),(2,2,2)],[(2,0,0),(2,0,1),(2,0,2),(2,2,0),(2,2,1),(3,2,2)],[(2,0,0),(2,0,1),(2,0,2),(2,2,0),(3,1,2)],[(2,0,0),(2,0,1),(2,0,2),(3,0,2),(2,2,2)],[(2,0,0),(2,0,1),(2,0,2),(3,0,2),(3,2,2)],[(2,0,0),(2,0,1),(3,2,0),(2,1,2),(2,2,0),(2,2,1)],[(2,0,0),(2,0,1),(3,2,0),(2,1,2),(3,0,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(0,0,2),(0,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(0,0,2),(1,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(1,2,0),(0,1,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(1,2,0),(1,2,1),(0,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(1,2,0),(1,2,1),(1,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(2,2,0),(2,2,1),(2,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(2,2,0),(2,2,1),(3,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(2,2,0),(3,1,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(3,0,2),(2,2,2)],[(2,0,0),(2,0,1),(3,2,0),(3,2,1),(3,0,2),(3,2,2)],[(2,0,0),(2,0,1),(4,2,0),(4,2,1),(4,2,2),(2,2,0),(2,2,1)],[(2,0,0),(2,0,1),(4,2,0),(4,2,1),(4,2,2),(3,0,2)],[(2,0,0),(2,0,1),(4,2,0),(4,2,1),(5,2,2),(2,2,0),(2,2,1)],[(2,0,0),(2,0,1),(4,2,0),(4,2,1),(5,2,2),(3,0,2)],[(2,0,0),(2,0,1),(4,2,0),(5,1,2),(2,2,0),(2,2,1)],[(2,0,0),(2,0,1),(4,2,0),(5,1,2),(3,0,2)],[(2,0,0),(2,0,1),(5,0,2),(4,2,2),(2,2,0),(2,2,1)],[(2,0,0),(2,0,1),(5,0,2),(4,2,2),(3,0,2)],[(2,0,0),(2,0,1),(5,0,2),(5,2,2),(2,2,0),(2,2,1)],[(2,0,0),(2,0,1),(5,0,2),(5,2,2),(3,0,2)],[(2,0,0),(3,1,0),(2,1,1),(2,1,2),(2,2,0)],[(2,0,0),(3,1,0),(2,1,1),(3,2,1),(2,2,0),(2,2,2)],[(2,0,0),(3,1,0),(2,1,1),(3,2,1),(2,2,0),(3,2,2)],[(2,0,0),(3,1,0),(3,1,1),(0,0,2),(0,2,2)],[(2,0,0),(3,1,0),(3,1,1),(0,0,2),(1,2,2)],[(2,0,0),(3,1,0),(3,1,1),(1,2,0),(0,1,2)],[(2,0,0),(3,1,0),(3,1,1),(1,2,0),(1,2,1),(0,2,2)],[(2,0,0),(3,1,0),(3,1,1),(1,2,0),(1,2,1),(1,2,2)],[(2,0,0),(3,1,0),(3,1,1),(2,2,0),(2,2,1),(2,2,2)],[(2,0,0),(3,1,0),(3,1,1),(2,2,0),(2,2,1),(3,2,2)],[(2,0,0),(3,1,0),(3,1,1),(2,2,0),(3,1,2)],[(2,0,0),(3,1,0),(3,1,1),(3,0,2),(2,2,2)],[(2,0,0),(3,1,0),(3,1,1),(3,0,2),(3,2,2)],[(2,0,0),(4,1,0),(4,1,1),(4,1,2),(2,2,0)],[(2,0,0),(4,1,0),(4,1,1),(5,2,1),(4,2,2),(2,2,0)],[(2,0,0),(4,1,0),(4,1,1),(5,2,1),(5,2,2),(2,2,0)],[(2,0,0),(4,1,0),(5,1,1),(4,2,1),(4,2,2),(2,2,0)],[(2,0,0),(4,1,0),(5,1,1),(4,2,1),(5,2,2),(2,2,0)],[(2,0,0),(4,1,0),(5,1,1),(5,1,2),(2,2,0)],[(2,0,0),(5,0,1),(2,0,2),(5,2,1),(2,2,0),(2,2,2)],[(2,0,0),(5,0,1),(2,0,2),(5,2,1),(2,2,0),(3,2,2)],[(2,0,0),(5,0,1),(3,2,0),(5,2,1),(2,1,2),(2,2,0)],[(2,0,0),(5,0,1),(3,2,0),(5,2,1),(3,2,1),(2,2,0),(2,2,2)],[(2,0,0),(5,0,1),(3,2,0),(5,2,1),(3,2,1),(2,2,0),(3,2,2)],[(2,0,0),(5,0,1),(4,2,0),(4,2,1),(4,1,2),(2,2,0)],[(2,0,0),(5,0,1),(4,2,0),(4,2,1),(5,2,1),(4,2,2),(2,2,0)],[(2,0,0),(5,0,1),(4,2,0),(4,2,1),(5,2,1),(5,2,2),(2,2,0)],[(2,0,0),(5,0,1),(4,2,0),(5,1,2),(5,2,1),(2,2,0)],[(2,0,0),(5,0,1),(5,0,2),(4,1,2),(2,2,0)],[(2,0,0),(5,0,1),(5,0,2),(5,2,1),(4,2,2),(2,2,0)],[(2,0,0),(5,0,1),(5,0,2),(5,2,1),(5,2,2),(2,2,0)],[(3,0,0),(2,0,2),(2,1,0),(2,1,1),(2,2,2)],[(3,0,0),(2,0,2),(2,1,0),(2,1,1),(3,2,2)],[(3,0,0),(2,0,2),(3,0,1),(0,0,2),(0,2,2)],[(3,0,0),(2,0,2),(3,0,1),(0,0,2),(1,2,2)],[(3,0,0),(2,0,2),(3,0,1),(1,2,0),(0,1,2)],[(3,0,0),(2,0,2),(3,0,1),(1,2,0),(1,2,1),(0,2,2)],[(3,0,0),(2,0,2),(3,0,1),(1,2,0),(1,2,1),(1,2,2)],[(3,0,0),(2,0,2),(3,0,1),(2,2,0),(2,2,1),(2,2,2)],[(3,0,0),(2,0,2),(3,0,1),(2,2,0),(2,2,1),(3,2,2)],[(3,0,0),(2,0,2),(3,0,1),(2,2,0),(3,1,2)],[(3,0,0),(2,0,2),(3,0,1),(3,0,2),(2,2,2)],[(3,0,0),(2,0,2),(3,0,1),(3,0,2),(3,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(0,0,2),(0,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(0,0,2),(1,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(1,2,0),(0,1,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(1,2,0),(1,2,1),(0,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(1,2,0),(1,2,1),(1,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(2,2,0),(2,2,1),(2,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(2,2,0),(2,2,1),(3,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(2,2,0),(3,1,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(3,0,2),(2,2,2)],[(3,0,0),(3,2,0),(0,0,1),(0,2,1),(3,0,2),(3,2,2)],[(3,0,0),(3,2,0),(0,0,1),(1,1,2),(0,0,2)],[(3,0,0),(3,2,0),(0,0,1),(1,1,2),(1,2,0),(1,2,1)],[(3,0,0),(3,2,0),(1,1,0),(0,1,1),(0,1,2)],[(3,0,0),(3,2,0),(1,1,0),(0,1,1),(1,2,1),(0,2,2)],[(3,0,0),(3,2,0),(1,1,0),(0,1,1),(1,2,1),(1,2,2)],[(3,0,0),(3,2,0),(1,1,0),(1,1,1),(0,2,1),(0,2,2)],[(3,0,0),(3,2,0),(1,1,0),(1,1,1),(0,2,1),(1,2,2)],[(3,0,0),(3,2,0),(1,1,0),(1,1,1),(1,1,2)],[(3,0,0),(3,2,0),(2,1,0),(2,1,1),(2,1,2)],[(3,0,0),(3,2,0),(2,1,0),(2,1,1),(3,2,1),(2,2,2)],[(3,0,0),(3,2,0),(2,1,0),(2,1,1),(3,2,1),(3,2,2)],[(3,0,0),(3,2,0),(2,1,0),(3,1,1),(2,2,1),(2,2,2)],[(3,0,0),(3,2,0),(2,1,0),(3,1,1),(2,2,1),(3,2,2)],[(3,0,0),(3,2,0),(2,1,0),(3,1,1),(3,1,2)],[(3,0,0),(3,2,0),(3,0,1),(2,1,2),(2,2,0),(2,2,1)],[(3,0,0),(3,2,0),(3,0,1),(2,1,2),(3,0,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(0,0,2),(0,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(0,0,2),(1,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(1,2,0),(0,1,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(1,2,0),(1,2,1),(0,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(1,2,0),(1,2,1),(1,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(2,2,0),(2,2,1),(2,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(2,2,0),(2,2,1),(3,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(2,2,0),(3,1,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(3,0,2),(2,2,2)],[(3,0,0),(3,2,0),(3,0,1),(3,2,1),(3,0,2),(3,2,2)],[(3,0,0),(4,2,0),(4,2,1),(4,2,2),(2,1,0),(2,1,1)],[(3,0,0),(4,2,0),(4,2,1),(4,2,2),(3,0,1),(2,2,0),(2,2,1)],[(3,0,0),(4,2,0),(4,2,1),(4,2,2),(3,0,1),(3,0,2)],[(3,0,0),(4,2,0),(4,2,1),(5,2,2),(2,1,0),(2,1,1)],[(3,0,0),(4,2,0),(4,2,1),(5,2,2),(3,0,1),(2,2,0),(2,2,1)],[(3,0,0),(4,2,0),(4,2,1),(5,2,2),(3,0,1),(3,0,2)],[(3,0,0),(4,2,0),(5,1,2),(2,1,0),(2,1,1)],[(3,0,0),(4,2,0),(5,1,2),(3,0,1),(2,2,0),(2,2,1)],[(3,0,0),(4,2,0),(5,1,2),(3,0,1),(3,0,2)],[(3,0,0),(5,0,2),(4,2,2),(2,1,0),(2,1,1)],[(3,0,0),(5,0,2),(4,2,2),(3,0,1),(2,2,0),(2,2,1)],[(3,0,0),(5,0,2),(4,2,2),(3,0,1),(3,0,2)],[(3,0,0),(5,0,2),(5,2,2),(2,1,0),(2,1,1)],[(3,0,0),(5,0,2),(5,2,2),(3,0,1),(2,2,0),(2,2,1)],[(3,0,0),(5,0,2),(5,2,2),(3,0,1),(3,0,2)],[(4,0,0),(2,0,2),(4,0,1),(4,0,2),(2,2,2)],[(4,0,0),(2,0,2),(4,0,1),(4,0,2),(3,2,2)],[(4,0,0),(2,0,2),(4,0,1),(5,2,0),(5,2,1),(2,2,2)],[(4,0,0),(2,0,2),(4,0,1),(5,2,0),(5,2,1),(3,2,2)],[(4,0,0),(2,0,2),(5,1,0),(5,1,1),(2,2,2)],[(4,0,0),(2,0,2),(5,1,0),(5,1,1),(3,2,2)],[(4,0,0),(3,2,0),(4,0,1),(4,0,2),(2,1,2)],[(4,0,0),(3,2,0),(4,0,1),(4,0,2),(3,2,1),(2,2,2)],[(4,0,0),(3,2,0),(4,0,1),(4,0,2),(3,2,1),(3,2,2)],[(4,0,0),(3,2,0),(4,0,1),(5,2,0),(5,2,1),(2,1,2)],[(4,0,0),(3,2,0),(4,0,1),(5,2,0),(5,2,1),(3,2,1),(2,2,2)],[(4,0,0),(3,2,0),(4,0,1),(5,2,0),(5,2,1),(3,2,1),(3,2,2)],[(4,0,0),(3,2,0),(5,1,0),(5,1,1),(2,1,2)],[(4,0,0),(3,2,0),(5,1,0),(5,1,1),(3,2,1),(2,2,2)],[(4,0,0),(3,2,0),(5,1,0),(5,1,1),(3,2,1),(3,2,2)],[(4,0,0),(4,2,0),(0,1,0),(0,1,1),(0,1,2)],[(4,0,0),(4,2,0),(0,1,0),(0,1,1),(1,2,1),(0,2,2)],[(4,0,0),(4,2,0),(0,1,0),(0,1,1),(1,2,1),(1,2,2)],[(4,0,0),(4,2,0),(0,1,0),(1,1,1),(0,2,1),(0,2,2)],[(4,0,0),(4,2,0),(0,1,0),(1,1,1),(0,2,1),(1,2,2)],[(4,0,0),(4,2,0),(0,1,0),(1,1,1),(1,1,2)],[(4,0,0),(4,2,0),(1,0,1),(0,2,0),(0,2,1),(0,1,2)],[(4,0,0),(4,2,0),(1,0,1),(0,2,0),(0,2,1),(1,2,1),(0,2,2)],[(4,0,0),(4,2,0),(1,0,1),(0,2,0),(0,2,1),(1,2,1),(1,2,2)],[(4,0,0),(4,2,0),(1,0,1),(0,2,0),(1,1,2),(1,2,1)],[(4,0,0),(4,2,0),(1,0,1),(1,0,2),(0,1,2)],[(4,0,0),(4,2,0),(1,0,1),(1,0,2),(1,2,1),(0,2,2)],[(4,0,0),(4,2,0),(1,0,1),(1,0,2),(1,2,1),(1,2,2)],[(4,0,0),(4,2,0),(1,0,1),(4,0,2),(4,2,2),(1,2,1)],[(4,0,0),(4,2,0),(1,0,1),(4,0,2),(5,2,2),(1,2,1)],[(4,0,0),(4,2,0),(1,0,1),(5,2,0),(4,1,2),(1,2,1)],[(4,0,0),(4,2,0),(1,0,1),(5,2,0),(5,2,1),(4,2,2),(1,2,1)],[(4,0,0),(4,2,0),(1,0,1),(5,2,0),(5,2,1),(5,2,2),(1,2,1)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(0,2,0),(0,2,1),(0,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(0,2,0),(0,2,1),(1,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(0,2,0),(1,1,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(1,0,2),(0,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(1,0,2),(1,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(4,0,2),(4,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(4,0,2),(5,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(5,2,0),(4,1,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(5,2,0),(5,2,1),(4,2,2)],[(4,0,0),(4,2,0),(4,0,1),(4,2,1),(5,2,0),(5,2,1),(5,2,2)],[(4,0,0),(4,2,0),(4,0,1),(5,1,2),(4,0,2)],[(4,0,0),(4,2,0),(4,0,1),(5,1,2),(5,2,0),(5,2,1)],[(4,0,0),(4,2,0),(5,1,0),(4,1,1),(4,1,2)],[(4,0,0),(4,2,0),(5,1,0),(4,1,1),(5,2,1),(4,2,2)],[(4,0,0),(4,2,0),(5,1,0),(4,1,1),(5,2,1),(5,2,2)],[(4,0,0),(4,2,0),(5,1,0),(5,1,1),(4,2,1),(4,2,2)],[(4,0,0),(4,2,0),(5,1,0),(5,1,1),(4,2,1),(5,2,2)],[(4,0,0),(4,2,0),(5,1,0),(5,1,1),(5,1,2)],[(4,0,0),(5,0,2),(4,0,1),(0,2,0),(0,2,1),(0,2,2)],[(4,0,0),(5,0,2),(4,0,1),(0,2,0),(0,2,1),(1,2,2)],[(4,0,0),(5,0,2),(4,0,1),(0,2,0),(1,1,2)],[(4,0,0),(5,0,2),(4,0,1),(1,0,2),(0,2,2)],[(4,0,0),(5,0,2),(4,0,1),(1,0,2),(1,2,2)],[(4,0,0),(5,0,2),(4,0,1),(4,0,2),(4,2,2)],[(4,0,0),(5,0,2),(4,0,1),(4,0,2),(5,2,2)],[(4,0,0),(5,0,2),(4,0,1),(5,2,0),(4,1,2)],[(4,0,0),(5,0,2),(4,0,1),(5,2,0),(5,2,1),(4,2,2)],[(4,0,0),(5,0,2),(4,0,1),(5,2,0),(5,2,1),(5,2,2)],[(4,0,0),(5,0,2),(5,1,0),(5,1,1),(4,2,2)],[(4,0,0),(5,0,2),(5,1,0),(5,1,1),(5,2,2)],[(5,0,0),(2,0,1),(2,0,2),(5,2,0),(2,2,1),(2,2,2)],[(5,0,0),(2,0,1),(2,0,2),(5,2,0),(2,2,1),(3,2,2)],[(5,0,0),(2,0,1),(2,0,2),(5,2,0),(3,1,2)],[(5,0,0),(2,0,1),(3,2,0),(5,2,0),(2,1,2),(2,2,1)],[(5,0,0),(2,0,1),(3,2,0),(5,2,0),(3,2,1),(2,2,1),(2,2,2)],[(5,0,0),(2,0,1),(3,2,0),(5,2,0),(3,2,1),(2,2,1),(3,2,2)],[(5,0,0),(2,0,1),(3,2,0),(5,2,0),(3,2,1),(3,1,2)],[(5,0,0),(2,0,1),(4,2,0),(4,2,1),(5,2,0),(4,2,2),(2,2,1)],[(5,0,0),(2,0,1),(4,2,0),(4,2,1),(5,2,0),(5,2,2),(2,2,1)],[(5,0,0),(2,0,1),(4,2,0),(5,1,2),(5,2,0),(2,2,1)],[(5,0,0),(2,0,1),(5,0,2),(5,2,0),(4,2,2),(2,2,1)],[(5,0,0),(2,0,1),(5,0,2),(5,2,0),(5,2,2),(2,2,1)],[(5,0,0),(3,1,0),(5,2,0),(2,1,1),(2,1,2)],[(5,0,0),(3,1,0),(5,2,0),(2,1,1),(3,2,1),(2,2,2)],[(5,0,0),(3,1,0),(5,2,0),(2,1,1),(3,2,1),(3,2,2)],[(5,0,0),(3,1,0),(5,2,0),(3,1,1),(2,2,1),(2,2,2)],[(5,0,0),(3,1,0),(5,2,0),(3,1,1),(2,2,1),(3,2,2)],[(5,0,0),(3,1,0),(5,2,0),(3,1,1),(3,1,2)],[(5,0,0),(4,1,0),(4,1,1),(0,2,0),(0,2,1),(0,2,2)],[(5,0,0),(4,1,0),(4,1,1),(0,2,0),(0,2,1),(1,2,2)],[(5,0,0),(4,1,0),(4,1,1),(0,2,0),(1,1,2)],[(5,0,0),(4,1,0),(4,1,1),(1,0,2),(0,2,2)],[(5,0,0),(4,1,0),(4,1,1),(1,0,2),(1,2,2)],[(5,0,0),(4,1,0),(4,1,1),(4,0,2),(4,2,2)],[(5,0,0),(4,1,0),(4,1,1),(4,0,2),(5,2,2)],[(5,0,0),(4,1,0),(4,1,1),(5,2,0),(4,1,2)],[(5,0,0),(4,1,0),(4,1,1),(5,2,0),(5,2,1),(4,2,2)],[(5,0,0),(4,1,0),(4,1,1),(5,2,0),(5,2,1),(5,2,2)],[(5,0,0),(4,1,0),(5,1,1),(4,2,1),(5,2,0),(4,2,2)],[(5,0,0),(4,1,0),(5,1,1),(4,2,1),(5,2,0),(5,2,2)],[(5,0,0),(4,1,0),(5,1,1),(5,1,2),(5,2,0)],[(5,0,0),(5,0,1),(2,0,2),(4,0,2),(2,2,2)],[(5,0,0),(5,0,1),(2,0,2),(4,0,2),(3,2,2)],[(5,0,0),(5,0,1),(2,0,2),(5,2,0),(5,2,1),(2,2,2)],[(5,0,0),(5,0,1),(2,0,2),(5,2,0),(5,2,1),(3,2,2)],[(5,0,0),(5,0,1),(3,2,0),(4,0,2),(2,1,2)],[(5,0,0),(5,0,1),(3,2,0),(4,0,2),(3,2,1),(2,2,2)],[(5,0,0),(5,0,1),(3,2,0),(4,0,2),(3,2,1),(3,2,2)],[(5,0,0),(5,0,1),(3,2,0),(5,2,0),(5,2,1),(2,1,2)],[(5,0,0),(5,0,1),(3,2,0),(5,2,0),(5,2,1),(3,2,1),(2,2,2)],[(5,0,0),(5,0,1),(3,2,0),(5,2,0),(5,2,1),(3,2,1),(3,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(0,2,0),(0,2,1),(0,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(0,2,0),(0,2,1),(1,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(0,2,0),(1,1,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(1,0,2),(0,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(1,0,2),(1,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(4,0,2),(4,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(4,0,2),(5,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(5,2,0),(4,1,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(5,2,0),(5,2,1),(4,2,2)],[(5,0,0),(5,0,1),(4,2,0),(4,2,1),(5,2,0),(5,2,1),(5,2,2)],[(5,0,0),(5,0,1),(4,2,0),(5,1,2),(4,0,2)],[(5,0,0),(5,0,1),(4,2,0),(5,1,2),(5,2,0),(5,2,1)],[(5,0,0),(5,0,1),(5,0,2),(0,2,0),(0,2,1),(0,2,2)],[(5,0,0),(5,0,1),(5,0,2),(0,2,0),(0,2,1),(1,2,2)],[(5,0,0),(5,0,1),(5,0,2),(0,2,0),(1,1,2)],[(5,0,0),(5,0,1),(5,0,2),(1,0,2),(0,2,2)],[(5,0,0),(5,0,1),(5,0,2),(1,0,2),(1,2,2)],[(5,0,0),(5,0,1),(5,0,2),(4,0,2),(4,2,2)],[(5,0,0),(5,0,1),(5,0,2),(4,0,2),(5,2,2)],[(5,0,0),(5,0,1),(5,0,2),(5,2,0),(4,1,2)],[(5,0,0),(5,0,1),(5,0,2),(5,2,0),(5,2,1),(4,2,2)],[(5,0,0),(5,0,1),(5,0,2),(5,2,0),(5,2,1),(5,2,2)]]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verified_selections : selections = referenceLists := by decide +kernel

open CubeGeometry

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev GeometricChoice := {P : Fragment → Prop // ∀ c : Cell, ∃! f : Fragment, P f ∧ inFragment f c}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geometryRows : List (Finset Fragment) := referenceLists.reverse.map List.toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowMask (t : Finset Fragment) : Nat := ∑ p ∈ t, 2 ^ (9*p.1.val + 3*p.2.1.val + p.2.2.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rows_length : geometryRows.length = 378 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_keys_distinct : (geometryRows.map rowMask).Nodup := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rows_distinct : geometryRows.Nodup := List.Nodup.of_map rowMask rows_keys_distinct

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mem_rows (t : Finset Fragment) : t ∈ geometryRows ↔
    ∀ c : Cell, ∃! f : Fragment, f ∈ t ∧ inFragment f c := by
  rw [← covers_iff, verified_selections]
  simp [geometryRows]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def localRow (i : Fin 378) : Finset Fragment :=
  geometryRows[i.val]'(by simpa only [rows_length] using i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowChoice (i : Fin 378) : GeometricChoice :=
  ⟨fun p => p ∈ localRow i, (mem_rows _).mp (List.getElem_mem _)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def geometricIndex : Fin 378 ≃ GeometricChoice := by
  classical
  refine Equiv.ofBijective rowChoice ⟨?_, ?_⟩
  · intro i j he
    have ht : localRow i = localRow j := by
      ext p
      exact Iff.of_eq (congrFun (congrArg Subtype.val he) p)
    have hh := List.nodup_iff_injective_get.mp rows_distinct
    have hidx : (⟨i.val, by simpa only [rows_length] using i.isLt⟩ : Fin geometryRows.length) =
        ⟨j.val, by simpa only [rows_length] using j.isLt⟩ := hh ht
    exact Fin.ext (congrArg Fin.val hidx)
  · intro V
    let t := Finset.univ.filter V.val
    have hm : t ∈ geometryRows := (mem_rows t).mpr (by simpa [t] using V.property)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    refine ⟨⟨i, by simpa only [rows_length] using hi⟩, Subtype.ext ?_⟩
    funext p
    change (p ∈ geometryRows[i]) = V.val p
    rw [he]
    simp [t]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Features where
  x : Nat
  y : Nat
  z : Nat
  short : Nat
  hand : Nat
deriving DecidableEq, Repr, Inhabited

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def features (t : Finset Fragment) : Features :=
  ⟨packedFace (rawFace t 0),packedFace (rawFace t 1),packedFace (rawFace t 2),
    ∑ p ∈ t, localShort p, ∑ p ∈ t, countedHand (0,0,0) p⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def featuresAt (f : Features) (d : Axis) : Nat :=
  match d.val with | 0 => f.x | 1 => f.y | _ => f.z

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def requestsAt (f : Nat) (q : Orient) (j : Fin 3) : Bool :=
  let (l,_,t) := axes q
  let raw := if f < 8 then f else (f-7)*8
  raw.testBit (j.val + (if l.val > t.val then 3 else 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem requests_separate : ∀ (d : Axis) (f g : Fin 15),
    (∀ q : Orient, (axes q).2.1 = d → ∀ j : Fin 3,
      requestsAt f.val q j = requestsAt g.val q j) → f = g := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numericFeatures : List Features := [⟨0,14,0,3,0⟩,⟨11,10,0,3,0⟩,⟨0,8,0,3,0⟩,⟨0,11,0,2,0⟩,⟨11,0,0,2,0⟩,⟨0,0,4,2,0⟩,⟨0,4,0,2,0⟩,⟨0,1,0,3,0⟩,⟨0,3,4,3,0⟩,⟨0,7,0,3,0⟩,⟨8,10,0,4,0⟩,⟨8,0,0,3,0⟩,⟨10,14,0,4,0⟩,⟨14,10,0,4,0⟩,⟨10,8,0,4,0⟩,⟨10,11,0,3,0⟩,⟨14,0,0,3,0⟩,⟨10,0,4,3,0⟩,⟨10,4,0,3,0⟩,⟨10,1,0,4,0⟩,⟨10,3,4,4,0⟩,⟨10,7,0,4,0⟩,⟨7,10,0,4,0⟩,⟨3,10,11,4,0⟩,⟨1,10,0,4,0⟩,⟨7,0,0,3,0⟩,⟨3,0,11,3,0⟩,⟨1,0,0,3,0⟩,⟨4,10,0,3,0⟩,⟨0,10,11,3,0⟩,⟨4,0,0,2,0⟩,⟨0,0,11,2,0⟩,⟨0,8,0,5,0⟩,⟨9,12,0,5,0⟩,⟨13,8,0,5,0⟩,⟨0,14,0,5,0⟩,⟨11,10,0,5,0⟩,⟨0,8,0,5,0⟩,⟨0,11,0,4,0⟩,⟨11,0,0,4,0⟩,⟨0,0,4,4,0⟩,⟨0,4,0,4,0⟩,⟨0,1,0,5,0⟩,⟨0,3,4,5,0⟩,⟨0,7,0,5,0⟩,⟨0,8,0,5,0⟩,⟨4,8,9,5,0⟩,⟨0,8,13,5,0⟩,⟨6,8,0,5,0⟩,⟨2,8,11,5,0⟩,⟨0,8,0,5,0⟩,⟨0,12,9,3,0⟩,⟨11,8,9,3,0⟩,⟨8,8,9,4,0⟩,⟨10,12,9,4,0⟩,⟨14,8,9,4,0⟩,⟨3,8,0,4,0⟩,⟨7,8,9,4,0⟩,⟨3,8,13,4,0⟩,⟨1,8,9,4,0⟩,⟨0,8,0,3,0⟩,⟨4,8,9,3,0⟩,⟨0,8,13,3,0⟩,⟨0,11,0,4,1⟩,⟨11,0,0,4,1⟩,⟨0,14,0,3,1⟩,⟨11,10,0,3,1⟩,⟨0,8,0,3,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,2,1⟩,⟨0,0,4,2,1⟩,⟨0,4,0,2,1⟩,⟨0,1,0,3,1⟩,⟨0,3,4,3,1⟩,⟨0,7,0,3,1⟩,⟨8,0,0,5,1⟩,⟨10,11,0,5,1⟩,⟨14,0,0,5,1⟩,⟨8,13,0,5,1⟩,⟨12,9,0,5,1⟩,⟨8,0,0,5,1⟩,⟨8,10,0,4,1⟩,⟨8,0,0,3,1⟩,⟨10,14,0,4,1⟩,⟨14,10,0,4,1⟩,⟨10,8,0,4,1⟩,⟨10,11,0,3,1⟩,⟨14,0,0,3,1⟩,⟨10,0,4,3,1⟩,⟨10,4,0,3,1⟩,⟨10,1,0,4,1⟩,⟨10,3,4,4,1⟩,⟨10,7,0,4,1⟩,⟨8,14,2,4,1⟩,⟨12,10,2,4,1⟩,⟨8,8,2,4,1⟩,⟨8,11,2,3,1⟩,⟨12,0,2,3,1⟩,⟨8,0,6,3,1⟩,⟨8,4,2,3,1⟩,⟨8,0,0,3,1⟩,⟨8,1,2,4,1⟩,⟨8,3,6,4,1⟩,⟨8,7,2,4,1⟩,⟨8,3,0,4,1⟩,⟨8,0,0,5,1⟩,⟨8,2,4,5,1⟩,⟨8,6,0,5,1⟩,⟨8,0,6,5,1⟩,⟨8,4,2,5,1⟩,⟨8,0,0,5,1⟩,⟨7,0,0,5,1⟩,⟨3,0,11,5,1⟩,⟨1,0,0,5,1⟩,⟨7,10,0,4,1⟩,⟨3,10,11,4,1⟩,⟨1,10,0,4,1⟩,⟨7,0,0,3,1⟩,⟨3,0,11,3,1⟩,⟨1,0,0,3,1⟩,⟨4,0,0,4,1⟩,⟨0,0,11,4,1⟩,⟨4,10,0,3,1⟩,⟨0,10,11,3,1⟩,⟨4,0,0,2,1⟩,⟨0,0,11,2,1⟩,⟨0,11,0,2,0⟩,⟨0,11,10,3,0⟩,⟨0,11,0,4,0⟩,⟨11,0,0,2,0⟩,⟨11,0,10,3,0⟩,⟨11,0,0,4,0⟩,⟨8,0,0,3,0⟩,⟨8,0,10,4,0⟩,⟨8,0,0,5,0⟩,⟨10,11,0,3,0⟩,⟨10,11,10,4,0⟩,⟨10,11,0,5,0⟩,⟨14,0,0,3,0⟩,⟨14,0,10,4,0⟩,⟨14,0,0,5,0⟩,⟨7,0,0,3,0⟩,⟨3,0,11,3,0⟩,⟨3,0,8,4,0⟩,⟨7,0,10,4,0⟩,⟨3,0,14,4,0⟩,⟨3,0,7,4,0⟩,⟨3,4,3,4,0⟩,⟨3,0,1,4,0⟩,⟨3,0,4,3,0⟩,⟨3,4,0,3,0⟩,⟨1,0,0,3,0⟩,⟨1,0,10,4,0⟩,⟨1,0,0,5,0⟩,⟨5,0,9,5,0⟩,⟨1,0,13,5,0⟩,⟨7,0,0,5,0⟩,⟨3,0,11,5,0⟩,⟨1,0,0,5,0⟩,⟨1,0,0,5,0⟩,⟨1,2,4,5,0⟩,⟨1,6,0,5,0⟩,⟨1,0,6,5,0⟩,⟨1,4,2,5,0⟩,⟨1,0,0,5,0⟩,⟨1,0,3,4,0⟩,⟨1,0,0,3,0⟩,⟨5,2,0,3,0⟩,⟨1,2,11,3,0⟩,⟨1,2,8,4,0⟩,⟨5,2,10,4,0⟩,⟨1,2,14,4,0⟩,⟨1,2,7,4,0⟩,⟨1,6,3,4,0⟩,⟨1,2,1,4,0⟩,⟨1,2,4,3,0⟩,⟨1,6,0,3,0⟩,⟨4,0,0,2,0⟩,⟨0,0,11,2,0⟩,⟨0,0,8,3,0⟩,⟨4,0,10,3,0⟩,⟨0,0,14,3,0⟩,⟨0,0,7,3,0⟩,⟨0,4,3,3,0⟩,⟨0,0,1,3,0⟩,⟨0,0,4,2,0⟩,⟨0,4,0,2,0⟩,⟨4,0,0,4,0⟩,⟨0,0,11,4,0⟩,⟨0,13,8,3,1⟩,⟨11,9,8,3,1⟩,⟨0,0,8,3,1⟩,⟨8,9,8,4,1⟩,⟨10,13,8,4,1⟩,⟨14,9,8,4,1⟩,⟨10,0,8,4,1⟩,⟨7,9,8,4,1⟩,⟨3,9,12,4,1⟩,⟨1,9,8,4,1⟩,⟨4,9,8,3,1⟩,⟨0,9,12,3,1⟩,⟨0,0,8,5,1⟩,⟨9,11,8,5,1⟩,⟨13,0,8,5,1⟩,⟨0,13,8,5,1⟩,⟨11,9,8,5,1⟩,⟨0,0,8,5,1⟩,⟨4,0,0,4,1⟩,⟨0,0,11,4,1⟩,⟨0,0,8,5,1⟩,⟨4,0,10,5,1⟩,⟨0,0,14,5,1⟩,⟨0,0,7,5,1⟩,⟨0,4,3,5,1⟩,⟨0,0,1,5,1⟩,⟨0,0,4,4,1⟩,⟨0,4,0,4,1⟩,⟨6,0,8,5,1⟩,⟨2,0,12,5,1⟩,⟨0,0,8,5,1⟩,⟨0,11,0,2,1⟩,⟨0,11,10,3,1⟩,⟨11,0,0,2,1⟩,⟨11,0,10,3,1⟩,⟨8,0,0,3,1⟩,⟨8,0,10,4,1⟩,⟨10,11,0,3,1⟩,⟨10,11,10,4,1⟩,⟨14,0,0,3,1⟩,⟨14,0,10,4,1⟩,⟨7,0,0,3,1⟩,⟨3,0,11,3,1⟩,⟨3,0,8,4,1⟩,⟨7,0,10,4,1⟩,⟨3,0,14,4,1⟩,⟨3,0,7,4,1⟩,⟨3,4,3,4,1⟩,⟨3,0,1,4,1⟩,⟨3,0,4,3,1⟩,⟨3,4,0,3,1⟩,⟨1,0,0,3,1⟩,⟨1,0,10,4,1⟩,⟨4,0,0,2,1⟩,⟨0,0,11,2,1⟩,⟨0,0,8,3,1⟩,⟨4,0,10,3,1⟩,⟨0,0,14,3,1⟩,⟨0,0,7,3,1⟩,⟨0,4,3,3,1⟩,⟨0,0,1,3,1⟩,⟨0,0,4,2,1⟩,⟨0,4,0,2,1⟩,⟨0,0,1,5,0⟩,⟨9,11,1,5,0⟩,⟨13,0,1,5,0⟩,⟨0,13,1,5,0⟩,⟨11,9,1,5,0⟩,⟨0,0,1,5,0⟩,⟨0,10,1,4,0⟩,⟨0,0,1,3,0⟩,⟨9,14,1,4,0⟩,⟨13,10,1,4,0⟩,⟨9,8,1,4,0⟩,⟨9,11,1,3,0⟩,⟨13,0,1,3,0⟩,⟨9,0,5,3,0⟩,⟨9,4,1,3,0⟩,⟨9,1,1,4,0⟩,⟨9,3,5,4,0⟩,⟨9,7,1,4,0⟩,⟨0,14,3,4,0⟩,⟨0,14,0,3,0⟩,⟨11,10,3,4,0⟩,⟨11,10,0,3,0⟩,⟨0,8,3,4,0⟩,⟨0,8,0,3,0⟩,⟨0,11,3,3,0⟩,⟨0,11,0,2,0⟩,⟨11,0,3,3,0⟩,⟨11,0,0,2,0⟩,⟨4,0,0,2,0⟩,⟨0,0,11,2,0⟩,⟨0,0,8,3,0⟩,⟨4,0,10,3,0⟩,⟨0,0,14,3,0⟩,⟨0,0,7,3,0⟩,⟨0,4,3,3,0⟩,⟨0,0,1,3,0⟩,⟨0,0,4,2,0⟩,⟨0,4,0,2,0⟩,⟨0,1,3,4,0⟩,⟨0,1,0,3,0⟩,⟨4,3,0,3,0⟩,⟨0,3,11,3,0⟩,⟨0,3,8,4,0⟩,⟨4,3,10,4,0⟩,⟨0,3,14,4,0⟩,⟨0,3,7,4,0⟩,⟨0,7,3,4,0⟩,⟨0,3,1,4,0⟩,⟨0,3,4,3,0⟩,⟨0,7,0,3,0⟩,⟨0,0,1,5,0⟩,⟨0,2,5,5,0⟩,⟨0,6,1,5,0⟩,⟨4,0,0,4,0⟩,⟨0,0,11,4,0⟩,⟨0,0,8,5,0⟩,⟨4,0,10,5,0⟩,⟨0,0,14,5,0⟩,⟨0,0,7,5,0⟩,⟨0,4,3,5,0⟩,⟨0,0,1,5,0⟩,⟨0,0,4,4,0⟩,⟨0,4,0,4,0⟩,⟨0,14,0,5,1⟩,⟨0,14,3,4,1⟩,⟨0,14,0,3,1⟩,⟨11,10,0,5,1⟩,⟨11,10,3,4,1⟩,⟨11,10,0,3,1⟩,⟨0,8,0,5,1⟩,⟨0,8,3,4,1⟩,⟨0,8,0,3,1⟩,⟨0,11,0,4,1⟩,⟨0,11,3,3,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,4,1⟩,⟨11,0,3,3,1⟩,⟨11,0,0,2,1⟩,⟨0,0,4,4,1⟩,⟨0,4,0,4,1⟩,⟨4,0,0,2,1⟩,⟨0,0,11,2,1⟩,⟨0,0,8,3,1⟩,⟨4,0,10,3,1⟩,⟨0,0,14,3,1⟩,⟨0,0,7,3,1⟩,⟨0,4,3,3,1⟩,⟨0,0,1,3,1⟩,⟨0,0,4,2,1⟩,⟨0,4,0,2,1⟩,⟨6,1,0,3,1⟩,⟨2,1,11,3,1⟩,⟨2,1,8,4,1⟩,⟨6,1,10,4,1⟩,⟨2,1,14,4,1⟩,⟨2,1,7,4,1⟩,⟨2,5,3,4,1⟩,⟨2,1,1,4,1⟩,⟨2,1,4,3,1⟩,⟨2,5,0,3,1⟩,⟨0,1,0,3,1⟩,⟨0,1,10,4,1⟩,⟨0,1,0,5,1⟩,⟨4,1,9,5,1⟩,⟨0,1,13,5,1⟩,⟨6,1,0,5,1⟩,⟨2,1,11,5,1⟩,⟨0,1,0,5,1⟩,⟨0,1,0,5,1⟩,⟨0,3,4,5,1⟩,⟨0,7,0,5,1⟩,⟨0,1,6,5,1⟩,⟨0,5,2,5,1⟩,⟨0,1,0,5,1⟩,⟨0,1,3,4,1⟩,⟨0,1,0,3,1⟩,⟨4,3,0,3,1⟩,⟨0,3,11,3,1⟩,⟨0,3,8,4,1⟩,⟨4,3,10,4,1⟩,⟨0,3,14,4,1⟩,⟨0,3,7,4,1⟩,⟨0,7,3,4,1⟩,⟨0,3,1,4,1⟩,⟨0,3,4,3,1⟩,⟨0,7,0,3,1⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feature_correspondence : geometryRows.map features = numericFeatures := by decide +kernel

end PaintedCube.LocalConfigurations

/- Seams, paint and the finite assignment model -/
namespace PaintedCube.LocalConfigurations
open CubeGeometry

def GoodRow (t : Finset Fragment) : Prop :=
  (∀ q : Orient, ∀ j : Fin 3, decide ((q,2,j) ∈ t) =
    requestsAt (featuresAt (features t) (axes q).2.1) q j) ∧
  (∀ d : Axis, featuresAt (features t) d < 15) ∧ 2 ≤ (features t).short ∧
    (features t).hand ≤ 1 ∧ (∑ p ∈ t, countedHand (1,0,0) p) = 1-(features t).hand

instance (t : Finset Fragment) : Decidable (GoodRow t) := by unfold GoodRow; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified_ports : geometryRows.all (fun t => decide (GoodRow t)) = true := by decide +kernel

theorem row_good (i : Fin 378) : GoodRow (localRow i) := by
  exact of_decide_eq_true ((List.all_eq_true.mp verified_ports) _ (List.getElem_mem _))

def label (i : Fin 378) (d : Axis) : Fin 15 :=
  ⟨featuresAt (features (localRow i)) d, (row_good i).2.1 d⟩

def assigned (a : Side → Fin 378) (s : Side) (p : Fragment) := p ∈ localRow (a s)

def Seams (a : Side → Fin 378) : Prop :=
  (∀ j k : Fin 2, label (a (0,j,k)) 0 = label (a (1,j,k)) 0) ∧
  (∀ i k : Fin 2, label (a (i,0,k)) 1 = label (a (i,1,k)) 1) ∧
  (∀ i j : Fin 2, label (a (i,j,0)) 2 = label (a (i,j,1)) 2)

theorem matched_flips (a : Side → Fin 378) : Matched (assigned a) ↔
    ∀ s d, label (a s) d = label (a (flip s d)) d := by
  constructor
  · intro hm s d
    apply requests_separate d
    intro q hq j
    subst d
    change requestsAt (featuresAt _ _) q j = requestsAt (featuresAt _ _) q j
    rw [← (row_good (a s)).1 q j, ← (row_good (a (flip s (axes q).2.1))).1 q j]
    exact decide_eq_decide.mpr (hm s (q,2,j) rfl)
  · intro he s frag h
    rcases frag with ⟨q,i,j⟩
    have hi : i = 2 := Fin.ext h
    subst i
    unfold assigned
    apply decide_eq_decide.mp
    rw [(row_good (a s)).1 q j, (row_good (a (flip s (axes q).2.1))).1 q j]
    exact congrArg (fun f : Fin 15 => requestsAt f.val q j) (he s (axes q).2.1)

private theorem flip_x0 : ∀ j k : Fin 2, CubeGeometry.flip (0,j,k) 0 = (1,j,k) := by decide +kernel
private theorem flip_x1 : ∀ j k : Fin 2, CubeGeometry.flip (1,j,k) 0 = (0,j,k) := by decide +kernel
private theorem flip_y0 : ∀ i k : Fin 2, CubeGeometry.flip (i,0,k) 1 = (i,1,k) := by decide +kernel
private theorem flip_y1 : ∀ i k : Fin 2, CubeGeometry.flip (i,1,k) 1 = (i,0,k) := by decide +kernel
private theorem flip_z0 : ∀ i j : Fin 2, CubeGeometry.flip (i,j,0) 2 = (i,j,1) := by decide +kernel
private theorem flip_z1 : ∀ i j : Fin 2, CubeGeometry.flip (i,j,1) 2 = (i,j,0) := by decide +kernel

theorem seams_iff (a : Side → Fin 378) : Matched (assigned a) ↔ Seams a := by
  rw [matched_flips]
  constructor
  · intro h
    exact ⟨fun j k => by simpa only [flip_x0] using h (0,j,k) 0,
      fun i k => by simpa only [flip_y0] using h (i,0,k) 1,
      fun i j => by simpa only [flip_z0] using h (i,j,0) 2⟩
  · rintro ⟨hx,hy,hz⟩ ⟨i,j,k⟩ d
    fin_cases d
    · fin_cases i
      · change label (a (0,j,k)) 0 = label (a (CubeGeometry.flip (0,j,k) 0)) 0
        rw [flip_x0]
        exact hx j k
      · change label (a (1,j,k)) 0 = label (a (CubeGeometry.flip (1,j,k) 0)) 0
        rw [flip_x1]
        exact (hx j k).symm
    · fin_cases j
      · change label (a (i,0,k)) 1 = label (a (CubeGeometry.flip (i,0,k) 1)) 1
        rw [flip_y0]
        exact hy i k
      · change label (a (i,1,k)) 1 = label (a (CubeGeometry.flip (i,1,k) 1)) 1
        rw [flip_y1]
        exact (hy i k).symm
    · fin_cases k
      · change label (a (i,j,0)) 2 = label (a (CubeGeometry.flip (i,j,0) 2)) 2
        rw [flip_z0]
        exact hz i j
      · change label (a (i,j,1)) 2 = label (a (CubeGeometry.flip (i,j,1) 2)) 2
        rw [flip_z1]
        exact (hz i j).symm

theorem hand_sum (i : Fin 378) (s : Side) :
    (∑ p ∈ localRow i, countedHand s p) =
      if highOdd s then 1-(features (localRow i)).hand else (features (localRow i)).hand := by
  cases h : highOdd s with
  | false =>
    change (∑ p ∈ localRow i, countedHand s p) = ∑ p ∈ localRow i, countedHand (0,0,0) p
    apply Finset.sum_congr rfl
    intro p _
    simp only [countedHand, h]
    rfl
  | true =>
    have e : (∑ p ∈ localRow i, countedHand s p) = ∑ p ∈ localRow i, countedHand (1,0,0) p := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [countedHand,h]
      rfl
    exact e.trans (row_good i).2.2.2.2

def Scores (a : Side → Fin 378) : Prop :=
  (∑ s : Side, (features (localRow (a s))).short) = 24 ∧
  (∑ s : Side, if highOdd s then 1-(features (localRow (a s))).hand else
    (features (localRow (a s))).hand) = 4

theorem inventory_scores (a : Side → Fin 378) : LocalInventory (assigned a) ↔ Scores a := by
  classical
  have sum_set (T : Finset Fragment) (f : Fragment → ℕ) :
      (∑ p : Fragment, if p ∈ T then f p else 0) = ∑ p ∈ T, f p := by
    rw [← Finset.sum_filter]; simp
  have term (s : Side) (f : Fragment → ℕ) :
      (∑ p : Fragment, if assigned a s p then f p else 0) = ∑ p ∈ localRow (a s), f p := by
    calc
      _ = ∑ p : Fragment, if p ∈ localRow (a s) then f p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p ∈ localRow (a s) <;> simp [assigned,hp]
      _ = _ := sum_set _ _
  have hs : (∑ s : Side, ∑ p : Fragment, if assigned a s p then localShort p else 0) =
      ∑ s : Side, (features (localRow (a s))).short := by
    apply Finset.sum_congr rfl
    intro s _
    exact term s localShort
  have hh : (∑ s : Side, ∑ p : Fragment, if assigned a s p then countedHand s p else 0) =
      ∑ s : Side, if highOdd s then 1-(features (localRow (a s))).hand else
        (features (localRow (a s))).hand := by
    apply Finset.sum_congr rfl
    intro s _
    exact (term s (countedHand s)).trans (hand_sum _ s)
  unfold LocalInventory Scores
  rw [hs, hh]

theorem assigned_cover (a : Side → Fin 378) : LocalCover (assigned a) := fun s => (rowChoice (a s)).property

noncomputable def coveredAssignments : (Side → Fin 378) ≃ {A // LocalCover A} where
  toFun a := ⟨assigned a, assigned_cover a⟩
  invFun A s := geometricIndex.symm ⟨A.val s, A.property s⟩
  left_inv a := funext fun s => geometricIndex.symm_apply_apply (a s)
  right_inv A := by
    apply Subtype.ext
    funext s
    exact congrArg Subtype.val (geometricIndex.apply_symm_apply ⟨A.val s, A.property s⟩)

noncomputable def compatibleEquiv :
    {a : Side → Fin 378 // Seams a ∧ Scores a} ≃ {A // LocalCover A ∧ Matched A ∧ LocalInventory A} where
  toFun v := ⟨assigned v.val, assigned_cover _, (seams_iff _).mpr v.property.1,
    (inventory_scores _).mpr v.property.2⟩
  invFun A := by
    let a := coveredAssignments.symm ⟨A.val,A.property.1⟩
    have eq : assigned a = A.val := congrArg Subtype.val
      (coveredAssignments.apply_symm_apply ⟨A.val,A.property.1⟩)
    exact ⟨a, (seams_iff _).mp (eq ▸ A.property.2.1), (inventory_scores _).mp (eq ▸ A.property.2.2)⟩
  left_inv a := Subtype.ext (coveredAssignments.symm_apply_apply a.val)
  right_inv A := by
    apply Subtype.ext
    change assigned (coveredAssignments.symm ⟨A.val,A.property.1⟩) = A.val
    exact congrArg (fun a : {B // LocalCover B} => a.val) (coveredAssignments.apply_symm_apply ⟨A.val,A.property.1⟩)

theorem global_card : Nat.card {P // GlobalCover P ∧ GlobalInventory P} =
    Nat.card {a : Side → Fin 378 // Seams a ∧ Scores a} :=
  Nat.card_congr (paintedGluingEquiv.trans compatibleEquiv.symm)

end PaintedCube.LocalConfigurations

/- Exact transfer calculation -/
namespace PaintedCube

structure Tile where
  cells : Nat
  x : Nat
  y : Nat
  z : Nat
  short : Nat
  hand : Nat
deriving Inhabited, Repr, DecidableEq

def place (l w t i j : Nat) : Tile := Id.run do
  let mut cells := 0
  for u in [0:3] do
    for v in [i:min (i+2) 3] do
      cells := cells ||| (1 <<< (u * 3^l + v * 3^w + j * 3^t))
  let f := if i == 2 then 1 <<< (j + (if l > t then 3 else 0)) else 0
  return ⟨cells, if w == 0 then f else 0, if w == 1 then f else 0,
    if w == 2 then f else 0, if j == 0 then (if i == 2 then 1 else 2) else 0,
    if i == 0 && j == 0 && w == (l+1)%3 then 1 else 0⟩

def tiles : List Tile :=
  [(0,1,2),(0,2,1),(1,2,0),(1,0,2),(2,0,1),(2,1,0)].flatMap fun (l,w,t) =>
    (List.range 3).flatMap fun i => (List.range 3).map fun j => place l w t i j

def faceCode (f : Nat) : Nat := if f < 8 then f else 7 + f/8

structure Octant where
  x : Nat
  y : Nat
  z : Nat
  short : Nat
  hand : Nat
deriving Inhabited, Repr, DecidableEq

def covers : Nat → Nat → Octant → List Octant
  | fuel, remaining, o =>
    if remaining == 0 then [⟨faceCode o.x, faceCode o.y, faceCode o.z, o.short, o.hand⟩] else
    match fuel with
    | 0 => []
    | k+1 => Id.run do
      let first := remaining - (remaining &&& (remaining-1))
      let mut out := []
      for r in tiles do
        if r.cells &&& first != 0 && r.cells &&& remaining == r.cells then
          let next := ⟨o.x ||| r.x, o.y ||| r.y, o.z ||| r.z, o.short+r.short, o.hand+r.hand⟩
          out := covers k (remaining-r.cells) next ++ out
      return out

def octants := covers 9 (2^27-1) ⟨0,0,0,0,0⟩


abbrev Entry := Nat × Nat × Nat

def bits := 70

def pack (s h : Nat) : Nat := 1 <<< (bits * (9*s + h))

def slabAux : Nat → List Entry → List Entry → Nat × Nat → Nat × Nat
  | 0, _, _, acc | _, [], _, acc | _, _, [], acc => acc
  | n+1, a::as, b::bs, acc =>
    if a.1 < b.1 then slabAux n as (b::bs) acc else
    if a.1 > b.1 then slabAux n (a::as) bs acc else
    slabAux n as bs (acc.1 + a.2.1*b.2.2, acc.2 + a.2.2*b.2.1)


def byFace (z : Nat) := octants.filter fun o => o.z == z

abbrev Profile := List (Nat × List Entry)

def profile (os : List Octant) : Profile :=
  (List.range 15).filterMap fun y =>
    let row := os.filter (fun o => o.y == y)
    if row.isEmpty then none else
    some (y, (List.range 15).filterMap (fun x =>
      let choices := row.filter (fun o => o.x == x)
      if choices.isEmpty then none else some (x,
        (choices.map fun o => pack (o.short-2) o.hand).sum,
        (choices.map fun o => pack (o.short-2) (1-o.hand)).sum)))

def domino (os ps : Profile) : List Entry :=
  os.flatMap fun (y,a) => ps.filterMap fun (v,b) =>
    let (j,k) := slabAux 30 a b (0,0)
    if j == 0 && k == 0 then none else some (15*y+v, j, k)

def dominos : List (List Entry) :=
 (List.range 15).flatMap fun z => (List.range 15).map fun u =>
  domino (profile (byFace z)) (profile (byFace u))

def join (a b : List Entry) : Nat :=
  let (p,q) := slabAux 450 a b (0,0)
  ((p*q) >>> (bits*(9*8+4))) % (2^bits)

def block (a : List Entry) (rest : List (List Entry)) : Nat :=
  join a a + 2 * (rest.map (join a)).sum

def total : List (List Entry) → Nat
  | [] => 0
  | a::as => block a as + total as

def patternCount := total dominos



def rowWeight (w : Entry → Entry → Nat) (a : Entry) (bs : List Entry) :=
  (bs.map fun b => if a.1 = b.1 then w a b else 0).sum

def faceProduct (w : Entry → Entry → Nat) (as bs : List Entry) :=
  (as.map fun a => rowWeight w a bs).sum

@[simp] theorem faceProduct_nil (w : Entry → Entry → Nat) (as : List Entry) :
    faceProduct w as [] = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change 0 + faceProduct w as [] = 0
    simpa using ih

theorem rowWeight_zero (w : Entry → Entry → Nat) (a : Entry) (bs : List Entry)
    (h : ∀ b ∈ bs, a.1 ≠ b.1) : rowWeight w a bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hn := h b (by simp)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simpa [rowWeight, hn] using ht

theorem skipRight (w : Entry → Entry → Nat) (as : List Entry) (b : Entry) (bs : List Entry)
    (h : ∀ a ∈ as, a.1 ≠ b.1) :
    faceProduct w as (b::bs) = faceProduct w as bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hn := h a (by simp)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    unfold faceProduct at ht ⊢
    simpa [rowWeight, hn] using congrArg (rowWeight w a bs + ·) ht

def fwd (a b : Entry) := a.2.1*b.2.2
def rev (a b : Entry) := a.2.2*b.2.1

theorem slabAux_correct (fuel : Nat) (as bs : List Entry) (acc : Nat × Nat)
    (ha : as.Pairwise (fun a b => a.1 < b.1)) (hb : bs.Pairwise (fun a b => a.1 < b.1))
    (hf : as.length + bs.length ≤ fuel) :
    slabAux fuel as bs acc =
      (acc.1 + faceProduct fwd as bs, acc.2 + faceProduct rev as bs) := by
  induction fuel generalizing as bs acc with
  | zero =>
    have hz : as = [] ∧ bs = [] := by
      constructor <;> apply List.length_eq_zero_iff.mp <;> omega
    obtain ⟨rfl,rfl⟩ := hz
    simp [slabAux,faceProduct]
  | succ n ih =>
    cases as with
    | nil => simp [slabAux, faceProduct]
    | cons a as =>
      cases bs with
      | nil => simp [slabAux]
      | cons b bs =>
        obtain ⟨hA,hAs⟩ := List.pairwise_cons.mp ha
        obtain ⟨hB,hBs⟩ := List.pairwise_cons.mp hb
        simp only [List.length_cons] at hf
        by_cases h : a.1 < b.1
        · have hz : ∀ c ∈ b::bs, a.1 ≠ c.1 := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | h'
            · exact ne_of_lt h
            · exact ne_of_lt (lt_trans h (hB _ h'))
          rw [slabAux, if_pos h, ih _ _ _ hAs hb (by simp; omega)]
          simp [faceProduct, rowWeight_zero _ _ _ hz]
        · by_cases k : a.1 > b.1
          · have hz : ∀ c ∈ a::as, c.1 ≠ b.1 := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | h'
              · exact ne_of_gt k
              · exact ne_of_gt (lt_trans k (hA _ h'))
            rw [slabAux, if_neg h, if_pos k, ih _ _ _ ha hBs (by simp; omega),
              skipRight _ _ _ _ hz, skipRight _ _ _ _ hz]
          · have he : a.1 = b.1 := by omega
            have hz : ∀ c ∈ as, c.1 ≠ b.1 := fun c hc => by
              rw [← he]; exact ne_of_gt (hA _ hc)
            have hw : ∀ c ∈ bs, a.1 ≠ c.1 := fun c hc => by
              rw [he]; exact ne_of_lt (hB _ hc)
            have step (w : Entry → Entry → Nat) :
                faceProduct w (a::as) (b::bs) = w a b + faceProduct w as bs := by
              change rowWeight w a (b::bs) + faceProduct w as (b::bs) = _
              rw [skipRight w as b bs hz]
              simpa only [rowWeight, List.map_cons, List.sum_cons, if_pos he, add_assoc, Nat.zero_add] using
                congrArg (fun q => w a b + q + faceProduct w as bs) (rowWeight_zero w a bs hw)
            rw [slabAux, if_neg h, if_neg k, ih _ _ _ hAs hBs (by omega), step, step]
            simp [fwd, rev, Nat.add_assoc]

theorem slabAux_swap (fuel : Nat) (as bs : List Entry) (p q : Nat) :
    slabAux fuel bs as (q,p) = (slabAux fuel as bs (p,q)).swap := by
  induction fuel generalizing as bs p q with
  | zero => rfl
  | succ n ih =>
    cases as with
    | nil => cases bs <;> rfl
    | cons a as =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        by_cases h : a.1 < b.1
        · have h' : ¬ b.1 < a.1 := by omega
          simpa only [slabAux, if_pos h, if_neg h'] using ih as (b::bs) p q
        · by_cases k : b.1 < a.1
          · simpa only [slabAux, if_neg h, if_pos k] using ih (a::as) bs p q
          · simpa only [slabAux, if_neg h, if_neg k, Nat.mul_comm] using
              ih as bs (p+a.2.1*b.2.2) (q+a.2.2*b.2.1)

theorem join_comm (as bs : List Entry) : join as bs = join bs as := by
  unfold join
  rw [slabAux_swap 450 as bs 0 0]
  cases slabAux 450 as bs (0,0) with
  | mk p q => simp [Nat.mul_comm]

def allPairs {α : Type} (w : α → α → Nat) (xs ys : List α) : Nat :=
  (xs.map (fun x => (ys.map (w x)).sum)).sum

theorem pairs_cons_right {α : Type} (w : α → α → Nat) (xs : List α) (a : α)
    (ys : List α) : allPairs w xs (a::ys) = (xs.map (fun x => w x a)).sum + allPairs w xs ys := by
  induction xs with
  | nil => simp [allPairs]
  | cons x xs ih =>
    change (w x a + (ys.map (w x)).sum) + allPairs w xs (a::ys) =
      (w x a + (xs.map fun x => w x a).sum) + ((ys.map (w x)).sum + allPairs w xs ys)
    rw [ih]
    omega

theorem total_eq_allPairs (ds : List (List Entry)) : total ds = allPairs join ds ds := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    change block a ds + total ds = (join a a + (ds.map (join a)).sum) + allPairs join ds (a::ds)
    rw [pairs_cons_right, ih]
    have he : (fun x => join x a) = join a := funext (fun x => join_comm x a)
    rw [he]
    unfold block
    omega

def keyed {β : Type} (ks : List Nat) (f : Nat → Option β) : List (Nat × β) :=
  ks.filterMap fun k => (f k).map (k,·)

theorem keyed_lookup {β : Type} (xs : List Nat) (f : Nat → Option β) (k : Nat) :
    (keyed xs f).lookup k = if k ∈ xs then f k else none := by
  induction xs with
  | nil => simp [keyed]
  | cons a xs ih =>
    by_cases e : k = a
    · subst k
      cases hf : f a with
      | none => simp [keyed, hf] at ih ⊢; simpa [hf] using ih
      | some v => simp [keyed, hf]
    · have eb : (k == a) = false := beq_eq_false_iff_ne.mpr e
      cases hf : f a with
      | none => simpa [keyed, hf, e] using ih
      | some v => simpa [keyed, hf, List.lookup_cons, e, eb] using ih

def localRow (os : List Octant) (y : Nat) := os.filter (fun o => o.y == y)

def localCell (os : List Octant) (y x : Nat) :=
  (localRow os y).filter (fun o => o.x == x)

def weight (o : Octant) (opposite : Bool) : Nat :=
  pack (o.short-2) (if opposite then 1-o.hand else o.hand)

def population (os : List Octant) (y x : Nat) (opposite : Bool) : Nat :=
  ((localCell os y x).map fun o => weight o opposite).sum

def line (os : List Octant) (y : Nat) : List Entry :=
  keyed (List.range 15) fun x =>
    if (localCell os y x).isEmpty then none else some (population os y x false,population os y x true)

theorem keyConditional {β : Type} (c : Bool) (x : Nat) (v : β) :
    (if c then none else some (x,v)) = (if c then none else some v).map (x,·) := by
  cases c <;> rfl

theorem profile_keyed (os : List Octant) :
    profile os = keyed (List.range 15) (fun y =>
      if (localRow os y).isEmpty then none else some (line os y)) := by
  unfold profile keyed
  apply congrArg (fun f => (List.range 15).filterMap f)
  funext y
  by_cases he : (os.filter (fun o => o.y == y)).isEmpty
  · simp [localRow, he]
  · simp only [localRow, he, Bool.false_eq_true, if_false, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, true_and]
    unfold line keyed
    apply congrArg (fun f => (List.range 15).filterMap f)
    funext x
    exact keyConditional (localCell os y x).isEmpty x
      (population os y x false,population os y x true)

/- The stored directional weights come from exactly those octants with the
specified boundary codes. Empty buckets return zero in both components. -/
theorem profile_population (os : List Octant) {y x : Nat} (hy : y < 15) (hx : x < 15) :
    ((((profile os).lookup y).getD []).lookup x).getD (0,0) =
      (population os y x false, population os y x true) := by
  rw [profile_keyed, keyed_lookup, if_pos (List.mem_range.mpr hy)]
  by_cases he : (localRow os y).isEmpty
  · have hh : localRow os y = [] := List.isEmpty_iff.mp he
    simp [population, localCell, hh]
  · simp only [he, Bool.false_eq_true, if_false, Option.getD_some]
    rw [line, keyed_lookup, if_pos (List.mem_range.mpr hx)]
    by_cases hn : (localCell os y x).isEmpty
    · have hh : localCell os y x = [] := List.isEmpty_iff.mp hn
      simp [population, hh]
    · simp [hn]


end PaintedCube

/- Kernel-checked arithmetic checkpoints -/
namespace PaintedCube

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
def allO : List Octant := [⟨0,14,0,3,0⟩,⟨11,10,0,3,0⟩,⟨0,8,0,3,0⟩,⟨0,11,0,2,0⟩,⟨11,0,0,2,0⟩,⟨0,0,4,2,0⟩,⟨0,4,0,2,0⟩,⟨0,1,0,3,0⟩,⟨0,3,4,3,0⟩,⟨0,7,0,3,0⟩,⟨8,10,0,4,0⟩,⟨8,0,0,3,0⟩,⟨10,14,0,4,0⟩,⟨14,10,0,4,0⟩,⟨10,8,0,4,0⟩,⟨10,11,0,3,0⟩,⟨14,0,0,3,0⟩,⟨10,0,4,3,0⟩,⟨10,4,0,3,0⟩,⟨10,1,0,4,0⟩,⟨10,3,4,4,0⟩,⟨10,7,0,4,0⟩,⟨7,10,0,4,0⟩,⟨3,10,11,4,0⟩,⟨1,10,0,4,0⟩,⟨7,0,0,3,0⟩,⟨3,0,11,3,0⟩,⟨1,0,0,3,0⟩,⟨4,10,0,3,0⟩,⟨0,10,11,3,0⟩,⟨4,0,0,2,0⟩,⟨0,0,11,2,0⟩,⟨0,8,0,5,0⟩,⟨9,12,0,5,0⟩,⟨13,8,0,5,0⟩,⟨0,14,0,5,0⟩,⟨11,10,0,5,0⟩,⟨0,8,0,5,0⟩,⟨0,11,0,4,0⟩,⟨11,0,0,4,0⟩,⟨0,0,4,4,0⟩,⟨0,4,0,4,0⟩,⟨0,1,0,5,0⟩,⟨0,3,4,5,0⟩,⟨0,7,0,5,0⟩,⟨0,8,0,5,0⟩,⟨4,8,9,5,0⟩,⟨0,8,13,5,0⟩,⟨6,8,0,5,0⟩,⟨2,8,11,5,0⟩,⟨0,8,0,5,0⟩,⟨0,12,9,3,0⟩,⟨11,8,9,3,0⟩,⟨8,8,9,4,0⟩,⟨10,12,9,4,0⟩,⟨14,8,9,4,0⟩,⟨3,8,0,4,0⟩,⟨7,8,9,4,0⟩,⟨3,8,13,4,0⟩,⟨1,8,9,4,0⟩,⟨0,8,0,3,0⟩,⟨4,8,9,3,0⟩,⟨0,8,13,3,0⟩,⟨0,11,0,4,1⟩,⟨11,0,0,4,1⟩,⟨0,14,0,3,1⟩,⟨11,10,0,3,1⟩,⟨0,8,0,3,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,2,1⟩,⟨0,0,4,2,1⟩,⟨0,4,0,2,1⟩,⟨0,1,0,3,1⟩,⟨0,3,4,3,1⟩,⟨0,7,0,3,1⟩,⟨8,0,0,5,1⟩,⟨10,11,0,5,1⟩,⟨14,0,0,5,1⟩,⟨8,13,0,5,1⟩,⟨12,9,0,5,1⟩,⟨8,0,0,5,1⟩,⟨8,10,0,4,1⟩,⟨8,0,0,3,1⟩,⟨10,14,0,4,1⟩,⟨14,10,0,4,1⟩,⟨10,8,0,4,1⟩,⟨10,11,0,3,1⟩,⟨14,0,0,3,1⟩,⟨10,0,4,3,1⟩,⟨10,4,0,3,1⟩,⟨10,1,0,4,1⟩,⟨10,3,4,4,1⟩,⟨10,7,0,4,1⟩,⟨8,14,2,4,1⟩,⟨12,10,2,4,1⟩,⟨8,8,2,4,1⟩,⟨8,11,2,3,1⟩,⟨12,0,2,3,1⟩,⟨8,0,6,3,1⟩,⟨8,4,2,3,1⟩,⟨8,0,0,3,1⟩,⟨8,1,2,4,1⟩,⟨8,3,6,4,1⟩,⟨8,7,2,4,1⟩,⟨8,3,0,4,1⟩,⟨8,0,0,5,1⟩,⟨8,2,4,5,1⟩,⟨8,6,0,5,1⟩,⟨8,0,6,5,1⟩,⟨8,4,2,5,1⟩,⟨8,0,0,5,1⟩,⟨7,0,0,5,1⟩,⟨3,0,11,5,1⟩,⟨1,0,0,5,1⟩,⟨7,10,0,4,1⟩,⟨3,10,11,4,1⟩,⟨1,10,0,4,1⟩,⟨7,0,0,3,1⟩,⟨3,0,11,3,1⟩,⟨1,0,0,3,1⟩,⟨4,0,0,4,1⟩,⟨0,0,11,4,1⟩,⟨4,10,0,3,1⟩,⟨0,10,11,3,1⟩,⟨4,0,0,2,1⟩,⟨0,0,11,2,1⟩,⟨0,11,0,2,0⟩,⟨0,11,10,3,0⟩,⟨0,11,0,4,0⟩,⟨11,0,0,2,0⟩,⟨11,0,10,3,0⟩,⟨11,0,0,4,0⟩,⟨8,0,0,3,0⟩,⟨8,0,10,4,0⟩,⟨8,0,0,5,0⟩,⟨10,11,0,3,0⟩,⟨10,11,10,4,0⟩,⟨10,11,0,5,0⟩,⟨14,0,0,3,0⟩,⟨14,0,10,4,0⟩,⟨14,0,0,5,0⟩,⟨7,0,0,3,0⟩,⟨3,0,11,3,0⟩,⟨3,0,8,4,0⟩,⟨7,0,10,4,0⟩,⟨3,0,14,4,0⟩,⟨3,0,7,4,0⟩,⟨3,4,3,4,0⟩,⟨3,0,1,4,0⟩,⟨3,0,4,3,0⟩,⟨3,4,0,3,0⟩,⟨1,0,0,3,0⟩,⟨1,0,10,4,0⟩,⟨1,0,0,5,0⟩,⟨5,0,9,5,0⟩,⟨1,0,13,5,0⟩,⟨7,0,0,5,0⟩,⟨3,0,11,5,0⟩,⟨1,0,0,5,0⟩,⟨1,0,0,5,0⟩,⟨1,2,4,5,0⟩,⟨1,6,0,5,0⟩,⟨1,0,6,5,0⟩,⟨1,4,2,5,0⟩,⟨1,0,0,5,0⟩,⟨1,0,3,4,0⟩,⟨1,0,0,3,0⟩,⟨5,2,0,3,0⟩,⟨1,2,11,3,0⟩,⟨1,2,8,4,0⟩,⟨5,2,10,4,0⟩,⟨1,2,14,4,0⟩,⟨1,2,7,4,0⟩,⟨1,6,3,4,0⟩,⟨1,2,1,4,0⟩,⟨1,2,4,3,0⟩,⟨1,6,0,3,0⟩,⟨4,0,0,2,0⟩,⟨0,0,11,2,0⟩,⟨0,0,8,3,0⟩,⟨4,0,10,3,0⟩,⟨0,0,14,3,0⟩,⟨0,0,7,3,0⟩,⟨0,4,3,3,0⟩,⟨0,0,1,3,0⟩,⟨0,0,4,2,0⟩,⟨0,4,0,2,0⟩,⟨4,0,0,4,0⟩,⟨0,0,11,4,0⟩,⟨0,13,8,3,1⟩,⟨11,9,8,3,1⟩,⟨0,0,8,3,1⟩,⟨8,9,8,4,1⟩,⟨10,13,8,4,1⟩,⟨14,9,8,4,1⟩,⟨10,0,8,4,1⟩,⟨7,9,8,4,1⟩,⟨3,9,12,4,1⟩,⟨1,9,8,4,1⟩,⟨4,9,8,3,1⟩,⟨0,9,12,3,1⟩,⟨0,0,8,5,1⟩,⟨9,11,8,5,1⟩,⟨13,0,8,5,1⟩,⟨0,13,8,5,1⟩,⟨11,9,8,5,1⟩,⟨0,0,8,5,1⟩,⟨4,0,0,4,1⟩,⟨0,0,11,4,1⟩,⟨0,0,8,5,1⟩,⟨4,0,10,5,1⟩,⟨0,0,14,5,1⟩,⟨0,0,7,5,1⟩,⟨0,4,3,5,1⟩,⟨0,0,1,5,1⟩,⟨0,0,4,4,1⟩,⟨0,4,0,4,1⟩,⟨6,0,8,5,1⟩,⟨2,0,12,5,1⟩,⟨0,0,8,5,1⟩,⟨0,11,0,2,1⟩,⟨0,11,10,3,1⟩,⟨11,0,0,2,1⟩,⟨11,0,10,3,1⟩,⟨8,0,0,3,1⟩,⟨8,0,10,4,1⟩,⟨10,11,0,3,1⟩,⟨10,11,10,4,1⟩,⟨14,0,0,3,1⟩,⟨14,0,10,4,1⟩,⟨7,0,0,3,1⟩,⟨3,0,11,3,1⟩,⟨3,0,8,4,1⟩,⟨7,0,10,4,1⟩,⟨3,0,14,4,1⟩,⟨3,0,7,4,1⟩,⟨3,4,3,4,1⟩,⟨3,0,1,4,1⟩,⟨3,0,4,3,1⟩,⟨3,4,0,3,1⟩,⟨1,0,0,3,1⟩,⟨1,0,10,4,1⟩,⟨4,0,0,2,1⟩,⟨0,0,11,2,1⟩,⟨0,0,8,3,1⟩,⟨4,0,10,3,1⟩,⟨0,0,14,3,1⟩,⟨0,0,7,3,1⟩,⟨0,4,3,3,1⟩,⟨0,0,1,3,1⟩,⟨0,0,4,2,1⟩,⟨0,4,0,2,1⟩,⟨0,0,1,5,0⟩,⟨9,11,1,5,0⟩,⟨13,0,1,5,0⟩,⟨0,13,1,5,0⟩,⟨11,9,1,5,0⟩,⟨0,0,1,5,0⟩,⟨0,10,1,4,0⟩,⟨0,0,1,3,0⟩,⟨9,14,1,4,0⟩,⟨13,10,1,4,0⟩,⟨9,8,1,4,0⟩,⟨9,11,1,3,0⟩,⟨13,0,1,3,0⟩,⟨9,0,5,3,0⟩,⟨9,4,1,3,0⟩,⟨9,1,1,4,0⟩,⟨9,3,5,4,0⟩,⟨9,7,1,4,0⟩,⟨0,14,3,4,0⟩,⟨0,14,0,3,0⟩,⟨11,10,3,4,0⟩,⟨11,10,0,3,0⟩,⟨0,8,3,4,0⟩,⟨0,8,0,3,0⟩,⟨0,11,3,3,0⟩,⟨0,11,0,2,0⟩,⟨11,0,3,3,0⟩,⟨11,0,0,2,0⟩,⟨4,0,0,2,0⟩,⟨0,0,11,2,0⟩,⟨0,0,8,3,0⟩,⟨4,0,10,3,0⟩,⟨0,0,14,3,0⟩,⟨0,0,7,3,0⟩,⟨0,4,3,3,0⟩,⟨0,0,1,3,0⟩,⟨0,0,4,2,0⟩,⟨0,4,0,2,0⟩,⟨0,1,3,4,0⟩,⟨0,1,0,3,0⟩,⟨4,3,0,3,0⟩,⟨0,3,11,3,0⟩,⟨0,3,8,4,0⟩,⟨4,3,10,4,0⟩,⟨0,3,14,4,0⟩,⟨0,3,7,4,0⟩,⟨0,7,3,4,0⟩,⟨0,3,1,4,0⟩,⟨0,3,4,3,0⟩,⟨0,7,0,3,0⟩,⟨0,0,1,5,0⟩,⟨0,2,5,5,0⟩,⟨0,6,1,5,0⟩,⟨4,0,0,4,0⟩,⟨0,0,11,4,0⟩,⟨0,0,8,5,0⟩,⟨4,0,10,5,0⟩,⟨0,0,14,5,0⟩,⟨0,0,7,5,0⟩,⟨0,4,3,5,0⟩,⟨0,0,1,5,0⟩,⟨0,0,4,4,0⟩,⟨0,4,0,4,0⟩,⟨0,14,0,5,1⟩,⟨0,14,3,4,1⟩,⟨0,14,0,3,1⟩,⟨11,10,0,5,1⟩,⟨11,10,3,4,1⟩,⟨11,10,0,3,1⟩,⟨0,8,0,5,1⟩,⟨0,8,3,4,1⟩,⟨0,8,0,3,1⟩,⟨0,11,0,4,1⟩,⟨0,11,3,3,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,4,1⟩,⟨11,0,3,3,1⟩,⟨11,0,0,2,1⟩,⟨0,0,4,4,1⟩,⟨0,4,0,4,1⟩,⟨4,0,0,2,1⟩,⟨0,0,11,2,1⟩,⟨0,0,8,3,1⟩,⟨4,0,10,3,1⟩,⟨0,0,14,3,1⟩,⟨0,0,7,3,1⟩,⟨0,4,3,3,1⟩,⟨0,0,1,3,1⟩,⟨0,0,4,2,1⟩,⟨0,4,0,2,1⟩,⟨6,1,0,3,1⟩,⟨2,1,11,3,1⟩,⟨2,1,8,4,1⟩,⟨6,1,10,4,1⟩,⟨2,1,14,4,1⟩,⟨2,1,7,4,1⟩,⟨2,5,3,4,1⟩,⟨2,1,1,4,1⟩,⟨2,1,4,3,1⟩,⟨2,5,0,3,1⟩,⟨0,1,0,3,1⟩,⟨0,1,10,4,1⟩,⟨0,1,0,5,1⟩,⟨4,1,9,5,1⟩,⟨0,1,13,5,1⟩,⟨6,1,0,5,1⟩,⟨2,1,11,5,1⟩,⟨0,1,0,5,1⟩,⟨0,1,0,5,1⟩,⟨0,3,4,5,1⟩,⟨0,7,0,5,1⟩,⟨0,1,6,5,1⟩,⟨0,5,2,5,1⟩,⟨0,1,0,5,1⟩,⟨0,1,3,4,1⟩,⟨0,1,0,3,1⟩,⟨4,3,0,3,1⟩,⟨0,3,11,3,1⟩,⟨0,3,8,4,1⟩,⟨4,3,10,4,1⟩,⟨0,3,14,4,1⟩,⟨0,3,7,4,1⟩,⟨0,7,3,4,1⟩,⟨0,3,1,4,1⟩,⟨0,3,4,3,1⟩,⟨0,7,0,3,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
theorem allO_eq : octants = allO := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O0 : List Octant := [⟨0,14,0,3,0⟩,⟨11,10,0,3,0⟩,⟨0,8,0,3,0⟩,⟨0,11,0,2,0⟩,⟨11,0,0,2,0⟩,⟨0,4,0,2,0⟩,⟨0,1,0,3,0⟩,⟨0,7,0,3,0⟩,⟨8,10,0,4,0⟩,⟨8,0,0,3,0⟩,⟨10,14,0,4,0⟩,⟨14,10,0,4,0⟩,⟨10,8,0,4,0⟩,⟨10,11,0,3,0⟩,⟨14,0,0,3,0⟩,⟨10,4,0,3,0⟩,⟨10,1,0,4,0⟩,⟨10,7,0,4,0⟩,⟨7,10,0,4,0⟩,⟨1,10,0,4,0⟩,⟨7,0,0,3,0⟩,⟨1,0,0,3,0⟩,⟨4,10,0,3,0⟩,⟨4,0,0,2,0⟩,⟨0,8,0,5,0⟩,⟨9,12,0,5,0⟩,⟨13,8,0,5,0⟩,⟨0,14,0,5,0⟩,⟨11,10,0,5,0⟩,⟨0,8,0,5,0⟩,⟨0,11,0,4,0⟩,⟨11,0,0,4,0⟩,⟨0,4,0,4,0⟩,⟨0,1,0,5,0⟩,⟨0,7,0,5,0⟩,⟨0,8,0,5,0⟩,⟨6,8,0,5,0⟩,⟨0,8,0,5,0⟩,⟨3,8,0,4,0⟩,⟨0,8,0,3,0⟩,⟨0,11,0,4,1⟩,⟨11,0,0,4,1⟩,⟨0,14,0,3,1⟩,⟨11,10,0,3,1⟩,⟨0,8,0,3,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,2,1⟩,⟨0,4,0,2,1⟩,⟨0,1,0,3,1⟩,⟨0,7,0,3,1⟩,⟨8,0,0,5,1⟩,⟨10,11,0,5,1⟩,⟨14,0,0,5,1⟩,⟨8,13,0,5,1⟩,⟨12,9,0,5,1⟩,⟨8,0,0,5,1⟩,⟨8,10,0,4,1⟩,⟨8,0,0,3,1⟩,⟨10,14,0,4,1⟩,⟨14,10,0,4,1⟩,⟨10,8,0,4,1⟩,⟨10,11,0,3,1⟩,⟨14,0,0,3,1⟩,⟨10,4,0,3,1⟩,⟨10,1,0,4,1⟩,⟨10,7,0,4,1⟩,⟨8,0,0,3,1⟩,⟨8,3,0,4,1⟩,⟨8,0,0,5,1⟩,⟨8,6,0,5,1⟩,⟨8,0,0,5,1⟩,⟨7,0,0,5,1⟩,⟨1,0,0,5,1⟩,⟨7,10,0,4,1⟩,⟨1,10,0,4,1⟩,⟨7,0,0,3,1⟩,⟨1,0,0,3,1⟩,⟨4,0,0,4,1⟩,⟨4,10,0,3,1⟩,⟨4,0,0,2,1⟩,⟨0,11,0,2,0⟩,⟨0,11,0,4,0⟩,⟨11,0,0,2,0⟩,⟨11,0,0,4,0⟩,⟨8,0,0,3,0⟩,⟨8,0,0,5,0⟩,⟨10,11,0,3,0⟩,⟨10,11,0,5,0⟩,⟨14,0,0,3,0⟩,⟨14,0,0,5,0⟩,⟨7,0,0,3,0⟩,⟨3,4,0,3,0⟩,⟨1,0,0,3,0⟩,⟨1,0,0,5,0⟩,⟨7,0,0,5,0⟩,⟨1,0,0,5,0⟩,⟨1,0,0,5,0⟩,⟨1,6,0,5,0⟩,⟨1,0,0,5,0⟩,⟨1,0,0,3,0⟩,⟨5,2,0,3,0⟩,⟨1,6,0,3,0⟩,⟨4,0,0,2,0⟩,⟨0,4,0,2,0⟩,⟨4,0,0,4,0⟩,⟨4,0,0,4,1⟩,⟨0,4,0,4,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,2,1⟩,⟨8,0,0,3,1⟩,⟨10,11,0,3,1⟩,⟨14,0,0,3,1⟩,⟨7,0,0,3,1⟩,⟨3,4,0,3,1⟩,⟨1,0,0,3,1⟩,⟨4,0,0,2,1⟩,⟨0,4,0,2,1⟩,⟨0,14,0,3,0⟩,⟨11,10,0,3,0⟩,⟨0,8,0,3,0⟩,⟨0,11,0,2,0⟩,⟨11,0,0,2,0⟩,⟨4,0,0,2,0⟩,⟨0,4,0,2,0⟩,⟨0,1,0,3,0⟩,⟨4,3,0,3,0⟩,⟨0,7,0,3,0⟩,⟨4,0,0,4,0⟩,⟨0,4,0,4,0⟩,⟨0,14,0,5,1⟩,⟨0,14,0,3,1⟩,⟨11,10,0,5,1⟩,⟨11,10,0,3,1⟩,⟨0,8,0,5,1⟩,⟨0,8,0,3,1⟩,⟨0,11,0,4,1⟩,⟨0,11,0,2,1⟩,⟨11,0,0,4,1⟩,⟨11,0,0,2,1⟩,⟨0,4,0,4,1⟩,⟨4,0,0,2,1⟩,⟨0,4,0,2,1⟩,⟨6,1,0,3,1⟩,⟨2,5,0,3,1⟩,⟨0,1,0,3,1⟩,⟨0,1,0,5,1⟩,⟨6,1,0,5,1⟩,⟨0,1,0,5,1⟩,⟨0,1,0,5,1⟩,⟨0,7,0,5,1⟩,⟨0,1,0,5,1⟩,⟨0,1,0,3,1⟩,⟨4,3,0,3,1⟩,⟨0,7,0,3,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o0_eq : byFace 0 = O0 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O1 : List Octant := [⟨3,0,1,4,0⟩,⟨1,2,1,4,0⟩,⟨0,0,1,3,0⟩,⟨0,0,1,5,1⟩,⟨3,0,1,4,1⟩,⟨0,0,1,3,1⟩,⟨0,0,1,5,0⟩,⟨9,11,1,5,0⟩,⟨13,0,1,5,0⟩,⟨0,13,1,5,0⟩,⟨11,9,1,5,0⟩,⟨0,0,1,5,0⟩,⟨0,10,1,4,0⟩,⟨0,0,1,3,0⟩,⟨9,14,1,4,0⟩,⟨13,10,1,4,0⟩,⟨9,8,1,4,0⟩,⟨9,11,1,3,0⟩,⟨13,0,1,3,0⟩,⟨9,4,1,3,0⟩,⟨9,1,1,4,0⟩,⟨9,7,1,4,0⟩,⟨0,0,1,3,0⟩,⟨0,3,1,4,0⟩,⟨0,0,1,5,0⟩,⟨0,6,1,5,0⟩,⟨0,0,1,5,0⟩,⟨0,0,1,3,1⟩,⟨2,1,1,4,1⟩,⟨0,3,1,4,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o1_eq : byFace 1 = O1 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O2 : List Octant := [⟨8,14,2,4,1⟩,⟨12,10,2,4,1⟩,⟨8,8,2,4,1⟩,⟨8,11,2,3,1⟩,⟨12,0,2,3,1⟩,⟨8,4,2,3,1⟩,⟨8,1,2,4,1⟩,⟨8,7,2,4,1⟩,⟨8,4,2,5,1⟩,⟨1,4,2,5,0⟩,⟨0,5,2,5,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o2_eq : byFace 2 = O2 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O3 : List Octant := [⟨3,4,3,4,0⟩,⟨1,0,3,4,0⟩,⟨1,6,3,4,0⟩,⟨0,4,3,3,0⟩,⟨0,4,3,5,1⟩,⟨3,4,3,4,1⟩,⟨0,4,3,3,1⟩,⟨0,14,3,4,0⟩,⟨11,10,3,4,0⟩,⟨0,8,3,4,0⟩,⟨0,11,3,3,0⟩,⟨11,0,3,3,0⟩,⟨0,4,3,3,0⟩,⟨0,1,3,4,0⟩,⟨0,7,3,4,0⟩,⟨0,4,3,5,0⟩,⟨0,14,3,4,1⟩,⟨11,10,3,4,1⟩,⟨0,8,3,4,1⟩,⟨0,11,3,3,1⟩,⟨11,0,3,3,1⟩,⟨0,4,3,3,1⟩,⟨2,5,3,4,1⟩,⟨0,1,3,4,1⟩,⟨0,7,3,4,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o3_eq : byFace 3 = O3 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O4 : List Octant := [⟨0,0,4,2,0⟩,⟨0,3,4,3,0⟩,⟨10,0,4,3,0⟩,⟨10,3,4,4,0⟩,⟨0,0,4,4,0⟩,⟨0,3,4,5,0⟩,⟨0,0,4,2,1⟩,⟨0,3,4,3,1⟩,⟨10,0,4,3,1⟩,⟨10,3,4,4,1⟩,⟨8,2,4,5,1⟩,⟨3,0,4,3,0⟩,⟨1,2,4,5,0⟩,⟨1,2,4,3,0⟩,⟨0,0,4,2,0⟩,⟨0,0,4,4,1⟩,⟨3,0,4,3,1⟩,⟨0,0,4,2,1⟩,⟨0,0,4,2,0⟩,⟨0,3,4,3,0⟩,⟨0,0,4,4,0⟩,⟨0,0,4,4,1⟩,⟨0,0,4,2,1⟩,⟨2,1,4,3,1⟩,⟨0,3,4,5,1⟩,⟨0,3,4,3,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o4_eq : byFace 4 = O4 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O5 : List Octant := [⟨9,0,5,3,0⟩,⟨9,3,5,4,0⟩,⟨0,2,5,5,0⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o5_eq : byFace 5 = O5 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O6 : List Octant := [⟨8,0,6,3,1⟩,⟨8,3,6,4,1⟩,⟨8,0,6,5,1⟩,⟨1,0,6,5,0⟩,⟨0,1,6,5,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o6_eq : byFace 6 = O6 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O7 : List Octant := [⟨3,0,7,4,0⟩,⟨1,2,7,4,0⟩,⟨0,0,7,3,0⟩,⟨0,0,7,5,1⟩,⟨3,0,7,4,1⟩,⟨0,0,7,3,1⟩,⟨0,0,7,3,0⟩,⟨0,3,7,4,0⟩,⟨0,0,7,5,0⟩,⟨0,0,7,3,1⟩,⟨2,1,7,4,1⟩,⟨0,3,7,4,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o7_eq : byFace 7 = O7 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O8 : List Octant := [⟨3,0,8,4,0⟩,⟨1,2,8,4,0⟩,⟨0,0,8,3,0⟩,⟨0,13,8,3,1⟩,⟨11,9,8,3,1⟩,⟨0,0,8,3,1⟩,⟨8,9,8,4,1⟩,⟨10,13,8,4,1⟩,⟨14,9,8,4,1⟩,⟨10,0,8,4,1⟩,⟨7,9,8,4,1⟩,⟨1,9,8,4,1⟩,⟨4,9,8,3,1⟩,⟨0,0,8,5,1⟩,⟨9,11,8,5,1⟩,⟨13,0,8,5,1⟩,⟨0,13,8,5,1⟩,⟨11,9,8,5,1⟩,⟨0,0,8,5,1⟩,⟨0,0,8,5,1⟩,⟨6,0,8,5,1⟩,⟨0,0,8,5,1⟩,⟨3,0,8,4,1⟩,⟨0,0,8,3,1⟩,⟨0,0,8,3,0⟩,⟨0,3,8,4,0⟩,⟨0,0,8,5,0⟩,⟨0,0,8,3,1⟩,⟨2,1,8,4,1⟩,⟨0,3,8,4,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o8_eq : byFace 8 = O8 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O9 : List Octant := [⟨4,8,9,5,0⟩,⟨0,12,9,3,0⟩,⟨11,8,9,3,0⟩,⟨8,8,9,4,0⟩,⟨10,12,9,4,0⟩,⟨14,8,9,4,0⟩,⟨7,8,9,4,0⟩,⟨1,8,9,4,0⟩,⟨4,8,9,3,0⟩,⟨5,0,9,5,0⟩,⟨4,1,9,5,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o9_eq : byFace 9 = O9 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O10 : List Octant := [⟨0,11,10,3,0⟩,⟨11,0,10,3,0⟩,⟨8,0,10,4,0⟩,⟨10,11,10,4,0⟩,⟨14,0,10,4,0⟩,⟨7,0,10,4,0⟩,⟨1,0,10,4,0⟩,⟨5,2,10,4,0⟩,⟨4,0,10,3,0⟩,⟨4,0,10,5,1⟩,⟨0,11,10,3,1⟩,⟨11,0,10,3,1⟩,⟨8,0,10,4,1⟩,⟨10,11,10,4,1⟩,⟨14,0,10,4,1⟩,⟨7,0,10,4,1⟩,⟨1,0,10,4,1⟩,⟨4,0,10,3,1⟩,⟨4,0,10,3,0⟩,⟨4,3,10,4,0⟩,⟨4,0,10,5,0⟩,⟨4,0,10,3,1⟩,⟨6,1,10,4,1⟩,⟨0,1,10,4,1⟩,⟨4,3,10,4,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o10_eq : byFace 10 = O10 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O11 : List Octant := [⟨3,10,11,4,0⟩,⟨3,0,11,3,0⟩,⟨0,10,11,3,0⟩,⟨0,0,11,2,0⟩,⟨2,8,11,5,0⟩,⟨3,0,11,5,1⟩,⟨3,10,11,4,1⟩,⟨3,0,11,3,1⟩,⟨0,0,11,4,1⟩,⟨0,10,11,3,1⟩,⟨0,0,11,2,1⟩,⟨3,0,11,3,0⟩,⟨3,0,11,5,0⟩,⟨1,2,11,3,0⟩,⟨0,0,11,2,0⟩,⟨0,0,11,4,0⟩,⟨0,0,11,4,1⟩,⟨3,0,11,3,1⟩,⟨0,0,11,2,1⟩,⟨0,0,11,2,0⟩,⟨0,3,11,3,0⟩,⟨0,0,11,4,0⟩,⟨0,0,11,2,1⟩,⟨2,1,11,3,1⟩,⟨2,1,11,5,1⟩,⟨0,3,11,3,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o11_eq : byFace 11 = O11 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O12 : List Octant := [⟨3,9,12,4,1⟩,⟨0,9,12,3,1⟩,⟨2,0,12,5,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o12_eq : byFace 12 = O12 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O13 : List Octant := [⟨0,8,13,5,0⟩,⟨3,8,13,4,0⟩,⟨0,8,13,3,0⟩,⟨1,0,13,5,0⟩,⟨0,1,13,5,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o13_eq : byFace 13 = O13 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def O14 : List Octant := [⟨3,0,14,4,0⟩,⟨1,2,14,4,0⟩,⟨0,0,14,3,0⟩,⟨0,0,14,5,1⟩,⟨3,0,14,4,1⟩,⟨0,0,14,3,1⟩,⟨0,0,14,3,0⟩,⟨0,3,14,4,0⟩,⟨0,0,14,5,0⟩,⟨0,0,14,3,1⟩,⟨2,1,14,4,1⟩,⟨0,3,14,4,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem o14_eq : byFace 14 = O14 := by
  unfold byFace
  rw [allO_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P0 : Nat := (1 <<< 630)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P1 : Nat := (1 <<< 700)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P2 : Nat := (1 <<< 630) + (1 <<< 700)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P3 : Nat := (1 <<< 1260)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P4 : Nat := (1 <<< 1330)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P5 : Nat := (1 <<< 1260) + (1 <<< 1330)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P6 : Nat := (3 <<< 0) + (3 <<< 70) + (2 <<< 1260) + (2 <<< 1330)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P7 : Nat := (1 <<< 1400)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P8 : Nat := (1 <<< 1330) + (1 <<< 1400)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P9 : Nat := (1 <<< 1260) + (2 <<< 1330) + (1 <<< 1400)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P10 : Nat := (1 <<< 1890)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P11 : Nat := (1 <<< 630) + (1 <<< 1890)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P12 : Nat := (1 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P13 : Nat := (1 <<< 700) + (1 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P14 : Nat := (1 <<< 1890) + (1 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P15 : Nat := (2 <<< 630) + (2 <<< 700) + (1 <<< 1890) + (1 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P16 : Nat := (3 <<< 630) + (2 <<< 700) + (4 <<< 1890) + (1 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P17 : Nat := (3 <<< 630) + (3 <<< 700) + (2 <<< 1890) + (2 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P18 : Nat := (3 <<< 630) + (3 <<< 700) + (3 <<< 1890) + (3 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P19 : Nat := (2 <<< 630) + (3 <<< 700) + (1 <<< 1890) + (4 <<< 1960)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P20 : Nat := (1 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P21 : Nat := (1 <<< 1960) + (1 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P22 : Nat := (1 <<< 1890) + (2 <<< 1960) + (1 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P23 : Nat := (3 <<< 700) + (3 <<< 770) + (2 <<< 1960) + (2 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P24 : Nat := (3 <<< 630) + (6 <<< 700) + (3 <<< 770) + (2 <<< 1890) + (4 <<< 1960) + (2 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P25 : Nat := (3 <<< 700) + (3 <<< 770) + (3 <<< 1960) + (3 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P26 : Nat := (3 <<< 630) + (6 <<< 700) + (3 <<< 770) + (3 <<< 1890) + (6 <<< 1960) + (3 <<< 2030)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P27 : Nat := (1 <<< 2520)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P28 : Nat := (1 <<< 1260) + (2 <<< 2520)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P29 : Nat := (2 <<< 1260) + (6 <<< 2520)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P30 : Nat := (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P31 : Nat := (1 <<< 1330) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P32 : Nat := (1 <<< 1260) + (1 <<< 1330) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P33 : Nat := (1 <<< 1330) + (1 <<< 1400) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P34 : Nat := (1 <<< 1260) + (2 <<< 1330) + (1 <<< 1400) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P35 : Nat := (1 <<< 2520) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P36 : Nat := (1 <<< 1260) + (1 <<< 1330) + (1 <<< 2520) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P37 : Nat := (2 <<< 1260) + (2 <<< 1330) + (1 <<< 2520) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P38 : Nat := (1 <<< 1260) + (2 <<< 1330) + (1 <<< 1400) + (1 <<< 2520) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P39 : Nat := (1 <<< 1260) + (1 <<< 1330) + (2 <<< 2520) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P40 : Nat := (3 <<< 1260) + (2 <<< 1330) + (5 <<< 2520) + (1 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P41 : Nat := (2 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P42 : Nat := (1 <<< 1260) + (1 <<< 1330) + (2 <<< 2520) + (2 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P43 : Nat := (2 <<< 1260) + (2 <<< 1330) + (2 <<< 2520) + (2 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P44 : Nat := (3 <<< 1260) + (3 <<< 1330) + (2 <<< 2520) + (2 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P45 : Nat := (3 <<< 1260) + (2 <<< 1330) + (5 <<< 2520) + (2 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P46 : Nat := (2 <<< 1260) + (3 <<< 1330) + (1 <<< 2520) + (4 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P47 : Nat := (2 <<< 1260) + (3 <<< 1330) + (2 <<< 2520) + (5 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P48 : Nat := (3 <<< 1260) + (3 <<< 1330) + (6 <<< 2520) + (6 <<< 2590)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P49 : Nat := (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P50 : Nat := (1 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P51 : Nat := (1 <<< 1330) + (1 <<< 1400) + (1 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P52 : Nat := (1 <<< 1260) + (2 <<< 1330) + (1 <<< 1400) + (1 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P53 : Nat := (2 <<< 1330) + (2 <<< 1400) + (1 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P54 : Nat := (1 <<< 2520) + (2 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P55 : Nat := (1 <<< 1260) + (2 <<< 1330) + (1 <<< 1400) + (1 <<< 2520) + (2 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P56 : Nat := (2 <<< 1260) + (4 <<< 1330) + (2 <<< 1400) + (1 <<< 2520) + (2 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P57 : Nat := (2 <<< 1260) + (4 <<< 1330) + (2 <<< 1400) + (2 <<< 2520) + (3 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P58 : Nat := (3 <<< 1330) + (2 <<< 1400) + (4 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P59 : Nat := (3 <<< 1260) + (5 <<< 1330) + (2 <<< 1400) + (4 <<< 2520) + (5 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P60 : Nat := (3 <<< 1260) + (5 <<< 1330) + (2 <<< 1400) + (5 <<< 2520) + (6 <<< 2590) + (1 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P61 : Nat := (1 <<< 1400) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P62 : Nat := (1 <<< 1330) + (1 <<< 1400) + (1 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P63 : Nat := (1 <<< 1330) + (1 <<< 1400) + (2 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P64 : Nat := (2 <<< 1330) + (2 <<< 1400) + (2 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P65 : Nat := (3 <<< 1330) + (3 <<< 1400) + (2 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P66 : Nat := (2 <<< 1260) + (4 <<< 1330) + (2 <<< 1400) + (1 <<< 2520) + (3 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P67 : Nat := (2 <<< 1260) + (4 <<< 1330) + (2 <<< 1400) + (2 <<< 2520) + (4 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P68 : Nat := (3 <<< 1260) + (6 <<< 1330) + (3 <<< 1400) + (2 <<< 2520) + (4 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P69 : Nat := (3 <<< 1330) + (2 <<< 1400) + (5 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P70 : Nat := (3 <<< 1260) + (5 <<< 1330) + (2 <<< 1400) + (5 <<< 2520) + (7 <<< 2590) + (2 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P71 : Nat := (2 <<< 1260) + (5 <<< 1330) + (3 <<< 1400) + (1 <<< 2520) + (5 <<< 2590) + (4 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P72 : Nat := (9 <<< 0) + (18 <<< 70) + (9 <<< 140) + (12 <<< 1260) + (24 <<< 1330) + (12 <<< 1400) + (4 <<< 2520) + (8 <<< 2590) + (4 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P73 : Nat := (9 <<< 0) + (18 <<< 70) + (9 <<< 140) + (14 <<< 1260) + (28 <<< 1330) + (14 <<< 1400) + (4 <<< 2520) + (8 <<< 2590) + (4 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P74 : Nat := (2 <<< 1330) + (3 <<< 1400) + (1 <<< 2590) + (5 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P75 : Nat := (2 <<< 1330) + (3 <<< 1400) + (2 <<< 2590) + (5 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P76 : Nat := (2 <<< 1260) + (5 <<< 1330) + (3 <<< 1400) + (1 <<< 2520) + (6 <<< 2590) + (5 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P77 : Nat := (2 <<< 1260) + (5 <<< 1330) + (3 <<< 1400) + (2 <<< 2520) + (7 <<< 2590) + (5 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P78 : Nat := (9 <<< 0) + (18 <<< 70) + (9 <<< 140) + (14 <<< 1260) + (28 <<< 1330) + (14 <<< 1400) + (5 <<< 2520) + (10 <<< 2590) + (5 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P79 : Nat := (2 <<< 1400) + (6 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P80 : Nat := (3 <<< 1330) + (3 <<< 1400) + (6 <<< 2590) + (6 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P81 : Nat := (4 <<< 1260) + (8 <<< 1330) + (4 <<< 1400) + (6 <<< 2520) + (12 <<< 2590) + (6 <<< 2660)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P82 : Nat := (1 <<< 3150)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P83 : Nat := (1 <<< 1890) + (1 <<< 3150)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P84 : Nat := (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P85 : Nat := (1 <<< 1960) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P86 : Nat := (1 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P87 : Nat := (1 <<< 1890) + (1 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P88 : Nat := (1 <<< 1960) + (1 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P89 : Nat := (1 <<< 1890) + (1 <<< 1960) + (1 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P90 : Nat := (2 <<< 1890) + (2 <<< 1960) + (1 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P91 : Nat := (3 <<< 630) + (3 <<< 700) + (4 <<< 1890) + (4 <<< 1960) + (1 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P92 : Nat := (3 <<< 1890) + (2 <<< 1960) + (4 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P93 : Nat := (3 <<< 1890) + (2 <<< 1960) + (5 <<< 3150) + (1 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P94 : Nat := (3 <<< 1890) + (3 <<< 1960) + (2 <<< 3150) + (2 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P95 : Nat := (3 <<< 630) + (3 <<< 700) + (5 <<< 1890) + (5 <<< 1960) + (2 <<< 3150) + (2 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P96 : Nat := (3 <<< 630) + (3 <<< 700) + (6 <<< 1890) + (6 <<< 1960) + (2 <<< 3150) + (2 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P97 : Nat := (3 <<< 630) + (3 <<< 700) + (7 <<< 1890) + (7 <<< 1960) + (3 <<< 3150) + (3 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P98 : Nat := (2 <<< 1890) + (3 <<< 1960) + (1 <<< 3150) + (4 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P99 : Nat := (3 <<< 630) + (6 <<< 700) + (3 <<< 770) + (4 <<< 1890) + (7 <<< 1960) + (2 <<< 2030) + (1 <<< 3150) + (4 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P100 : Nat := (2 <<< 1890) + (3 <<< 1960) + (1 <<< 3150) + (5 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P101 : Nat := (2 <<< 1890) + (4 <<< 1960) + (1 <<< 3150) + (5 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P102 : Nat := (6 <<< 630) + (6 <<< 700) + (16 <<< 1890) + (16 <<< 1960) + (9 <<< 3150) + (9 <<< 3220)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P103 : Nat := (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P104 : Nat := (1 <<< 2030) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P105 : Nat := (1 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P106 : Nat := (1 <<< 1960) + (1 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P107 : Nat := (1 <<< 2030) + (1 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P108 : Nat := (1 <<< 1960) + (1 <<< 2030) + (1 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P109 : Nat := (2 <<< 1960) + (2 <<< 2030) + (1 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P110 : Nat := (3 <<< 700) + (3 <<< 770) + (4 <<< 1960) + (4 <<< 2030) + (1 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P111 : Nat := (1 <<< 1890) + (1 <<< 1960) + (1 <<< 3150) + (2 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P112 : Nat := (1 <<< 1960) + (1 <<< 2030) + (1 <<< 3150) + (2 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P113 : Nat := (2 <<< 1890) + (4 <<< 1960) + (2 <<< 2030) + (1 <<< 3150) + (2 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P114 : Nat := (3 <<< 630) + (6 <<< 700) + (3 <<< 770) + (4 <<< 1890) + (8 <<< 1960) + (4 <<< 2030) + (1 <<< 3150) + (2 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P115 : Nat := (3 <<< 1960) + (2 <<< 2030) + (4 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P116 : Nat := (3 <<< 630) + (6 <<< 700) + (3 <<< 770) + (2 <<< 1890) + (7 <<< 1960) + (4 <<< 2030) + (4 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P117 : Nat := (3 <<< 1960) + (2 <<< 2030) + (5 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P118 : Nat := (4 <<< 1960) + (2 <<< 2030) + (5 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P119 : Nat := (3 <<< 1890) + (5 <<< 1960) + (2 <<< 2030) + (4 <<< 3150) + (5 <<< 3220) + (1 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P120 : Nat := (3 <<< 1960) + (3 <<< 2030) + (2 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P121 : Nat := (3 <<< 700) + (3 <<< 770) + (5 <<< 1960) + (5 <<< 2030) + (2 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P122 : Nat := (3 <<< 700) + (3 <<< 770) + (6 <<< 1960) + (6 <<< 2030) + (2 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P123 : Nat := (6 <<< 630) + (12 <<< 700) + (6 <<< 770) + (7 <<< 1890) + (14 <<< 1960) + (7 <<< 2030) + (2 <<< 3150) + (4 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P124 : Nat := (6 <<< 630) + (12 <<< 700) + (6 <<< 770) + (8 <<< 1890) + (16 <<< 1960) + (8 <<< 2030) + (2 <<< 3150) + (4 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P125 : Nat := (9 <<< 630) + (15 <<< 700) + (6 <<< 770) + (18 <<< 1890) + (25 <<< 1960) + (7 <<< 2030) + (8 <<< 3150) + (10 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P126 : Nat := (9 <<< 630) + (15 <<< 700) + (6 <<< 770) + (19 <<< 1890) + (27 <<< 1960) + (8 <<< 2030) + (8 <<< 3150) + (10 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P127 : Nat := (9 <<< 630) + (15 <<< 700) + (6 <<< 770) + (20 <<< 1890) + (28 <<< 1960) + (8 <<< 2030) + (8 <<< 3150) + (10 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P128 : Nat := (9 <<< 630) + (15 <<< 700) + (6 <<< 770) + (20 <<< 1890) + (27 <<< 1960) + (7 <<< 2030) + (9 <<< 3150) + (11 <<< 3220) + (2 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P129 : Nat := (3 <<< 700) + (3 <<< 770) + (7 <<< 1960) + (7 <<< 2030) + (3 <<< 3220) + (3 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P130 : Nat := (6 <<< 630) + (12 <<< 700) + (6 <<< 770) + (9 <<< 1890) + (18 <<< 1960) + (9 <<< 2030) + (3 <<< 3150) + (6 <<< 3220) + (3 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P131 : Nat := (9 <<< 630) + (15 <<< 700) + (6 <<< 770) + (20 <<< 1890) + (29 <<< 1960) + (9 <<< 2030) + (9 <<< 3150) + (12 <<< 3220) + (3 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P132 : Nat := (2 <<< 1960) + (3 <<< 2030) + (1 <<< 3220) + (4 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P133 : Nat := (2 <<< 1890) + (5 <<< 1960) + (3 <<< 2030) + (1 <<< 3150) + (5 <<< 3220) + (4 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P134 : Nat := (2 <<< 1960) + (3 <<< 2030) + (1 <<< 3220) + (5 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P135 : Nat := (6 <<< 630) + (15 <<< 700) + (9 <<< 770) + (7 <<< 1890) + (25 <<< 1960) + (18 <<< 2030) + (2 <<< 3150) + (10 <<< 3220) + (8 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P136 : Nat := (6 <<< 630) + (15 <<< 700) + (9 <<< 770) + (8 <<< 1890) + (27 <<< 1960) + (19 <<< 2030) + (2 <<< 3150) + (10 <<< 3220) + (8 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P137 : Nat := (6 <<< 630) + (15 <<< 700) + (9 <<< 770) + (8 <<< 1890) + (28 <<< 1960) + (20 <<< 2030) + (2 <<< 3150) + (10 <<< 3220) + (8 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P138 : Nat := (6 <<< 700) + (6 <<< 770) + (16 <<< 1960) + (16 <<< 2030) + (9 <<< 3220) + (9 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P139 : Nat := (6 <<< 630) + (15 <<< 700) + (9 <<< 770) + (7 <<< 1890) + (27 <<< 1960) + (20 <<< 2030) + (2 <<< 3150) + (11 <<< 3220) + (9 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P140 : Nat := (6 <<< 630) + (15 <<< 700) + (9 <<< 770) + (9 <<< 1890) + (29 <<< 1960) + (20 <<< 2030) + (3 <<< 3150) + (12 <<< 3220) + (9 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P141 : Nat := (9 <<< 630) + (18 <<< 700) + (9 <<< 770) + (18 <<< 1890) + (36 <<< 1960) + (18 <<< 2030) + (9 <<< 3150) + (18 <<< 3220) + (9 <<< 3290)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P142 : Nat := (1 <<< 3780)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P143 : Nat := (1 <<< 2520) + (1 <<< 3780)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P144 : Nat := (1 <<< 1260) + (2 <<< 2520) + (1 <<< 3780)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P145 : Nat := (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P146 : Nat := (1 <<< 2590) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P147 : Nat := (1 <<< 1330) + (2 <<< 2590) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P148 : Nat := (1 <<< 1330) + (3 <<< 2590) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P149 : Nat := (2 <<< 1330) + (6 <<< 2590) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P150 : Nat := (2 <<< 2520) + (2 <<< 2590) + (1 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P151 : Nat := (2 <<< 1260) + (2 <<< 1330) + (3 <<< 2520) + (3 <<< 2590) + (1 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P152 : Nat := (2 <<< 1260) + (2 <<< 1330) + (4 <<< 2520) + (4 <<< 2590) + (1 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P153 : Nat := (3 <<< 1260) + (3 <<< 1330) + (7 <<< 2520) + (7 <<< 2590) + (1 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P154 : Nat := (3 <<< 2520) + (2 <<< 2590) + (4 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P155 : Nat := (3 <<< 1260) + (2 <<< 1330) + (7 <<< 2520) + (3 <<< 2590) + (4 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P156 : Nat := (3 <<< 1260) + (2 <<< 1330) + (8 <<< 2520) + (4 <<< 2590) + (4 <<< 3780) + (1 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P157 : Nat := (2 <<< 2590) + (2 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P158 : Nat := (1 <<< 1330) + (2 <<< 2590) + (2 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P159 : Nat := (2 <<< 2520) + (3 <<< 2590) + (1 <<< 3780) + (4 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P160 : Nat := (2 <<< 1260) + (3 <<< 1330) + (3 <<< 2520) + (8 <<< 2590) + (1 <<< 3780) + (4 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P161 : Nat := (2 <<< 1260) + (3 <<< 1330) + (4 <<< 2520) + (8 <<< 2590) + (1 <<< 3780) + (4 <<< 3850)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P162 : Nat := (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P163 : Nat := (1 <<< 2660) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P164 : Nat := (1 <<< 1400) + (2 <<< 2660) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P165 : Nat := (2 <<< 2590) + (2 <<< 2660) + (1 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P166 : Nat := (2 <<< 1330) + (2 <<< 1400) + (3 <<< 2590) + (3 <<< 2660) + (1 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P167 : Nat := (2 <<< 1330) + (2 <<< 1400) + (4 <<< 2590) + (4 <<< 2660) + (1 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P168 : Nat := (3 <<< 1330) + (3 <<< 1400) + (7 <<< 2590) + (7 <<< 2660) + (1 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P169 : Nat := (4 <<< 1260) + (8 <<< 1330) + (4 <<< 1400) + (4 <<< 2520) + (8 <<< 2590) + (4 <<< 2660) + (1 <<< 3780) + (2 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P170 : Nat := (4 <<< 1260) + (8 <<< 1330) + (4 <<< 1400) + (5 <<< 2520) + (10 <<< 2590) + (5 <<< 2660) + (1 <<< 3780) + (2 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P171 : Nat := (5 <<< 1260) + (10 <<< 1330) + (5 <<< 1400) + (8 <<< 2520) + (16 <<< 2590) + (8 <<< 2660) + (1 <<< 3780) + (2 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P172 : Nat := (9 <<< 0) + (18 <<< 70) + (9 <<< 140) + (16 <<< 1260) + (32 <<< 1330) + (16 <<< 1400) + (8 <<< 2520) + (16 <<< 2590) + (8 <<< 2660) + (1 <<< 3780) + (2 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P173 : Nat := (3 <<< 2590) + (2 <<< 2660) + (4 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P174 : Nat := (3 <<< 1330) + (2 <<< 1400) + (8 <<< 2590) + (3 <<< 2660) + (4 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P175 : Nat := (3 <<< 1330) + (2 <<< 1400) + (8 <<< 2590) + (4 <<< 2660) + (4 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P176 : Nat := (6 <<< 1260) + (10 <<< 1330) + (4 <<< 1400) + (11 <<< 2520) + (15 <<< 2590) + (4 <<< 2660) + (4 <<< 3780) + (5 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P177 : Nat := (6 <<< 1260) + (10 <<< 1330) + (4 <<< 1400) + (12 <<< 2520) + (16 <<< 2590) + (4 <<< 2660) + (4 <<< 3780) + (5 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P178 : Nat := (6 <<< 1260) + (10 <<< 1330) + (4 <<< 1400) + (12 <<< 2520) + (17 <<< 2590) + (5 <<< 2660) + (4 <<< 3780) + (5 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P179 : Nat := (2 <<< 1260) + (3 <<< 1330) + (3 <<< 2520) + (10 <<< 2590) + (2 <<< 2660) + (1 <<< 3780) + (8 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P180 : Nat := (3 <<< 1330) + (2 <<< 1400) + (2 <<< 2520) + (10 <<< 2590) + (3 <<< 2660) + (1 <<< 3780) + (8 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P181 : Nat := (9 <<< 1260) + (12 <<< 1330) + (4 <<< 1400) + (24 <<< 2520) + (22 <<< 2590) + (4 <<< 2660) + (16 <<< 3780) + (8 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P182 : Nat := (9 <<< 1260) + (12 <<< 1330) + (4 <<< 1400) + (26 <<< 2520) + (24 <<< 2590) + (5 <<< 2660) + (17 <<< 3780) + (8 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P183 : Nat := (9 <<< 1260) + (12 <<< 1330) + (4 <<< 1400) + (26 <<< 2520) + (24 <<< 2590) + (4 <<< 2660) + (18 <<< 3780) + (8 <<< 3850) + (1 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P184 : Nat := (2 <<< 2590) + (3 <<< 2660) + (1 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P185 : Nat := (2 <<< 1330) + (3 <<< 1400) + (3 <<< 2590) + (7 <<< 2660) + (1 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P186 : Nat := (2 <<< 1330) + (3 <<< 1400) + (4 <<< 2590) + (8 <<< 2660) + (1 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P187 : Nat := (4 <<< 1260) + (10 <<< 1330) + (6 <<< 1400) + (4 <<< 2520) + (15 <<< 2590) + (11 <<< 2660) + (1 <<< 3780) + (5 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P188 : Nat := (4 <<< 1260) + (10 <<< 1330) + (6 <<< 1400) + (4 <<< 2520) + (16 <<< 2590) + (12 <<< 2660) + (1 <<< 3780) + (5 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P189 : Nat := (4 <<< 1260) + (10 <<< 1330) + (6 <<< 1400) + (5 <<< 2520) + (17 <<< 2590) + (12 <<< 2660) + (1 <<< 3780) + (5 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P190 : Nat := (6 <<< 1260) + (13 <<< 1330) + (6 <<< 1400) + (12 <<< 2520) + (30 <<< 2590) + (11 <<< 2660) + (4 <<< 3780) + (18 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P191 : Nat := (6 <<< 1260) + (13 <<< 1330) + (6 <<< 1400) + (11 <<< 2520) + (30 <<< 2590) + (12 <<< 2660) + (4 <<< 3780) + (18 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P192 : Nat := (6 <<< 1260) + (14 <<< 1330) + (6 <<< 1400) + (12 <<< 2520) + (32 <<< 2590) + (12 <<< 2660) + (4 <<< 3780) + (18 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P193 : Nat := (6 <<< 1260) + (13 <<< 1330) + (6 <<< 1400) + (12 <<< 2520) + (31 <<< 2590) + (12 <<< 2660) + (4 <<< 3780) + (19 <<< 3850) + (4 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P194 : Nat := (18 <<< 0) + (36 <<< 70) + (18 <<< 140) + (44 <<< 1260) + (90 <<< 1330) + (44 <<< 1400) + (38 <<< 2520) + (88 <<< 2590) + (38 <<< 2660) + (10 <<< 3780) + (38 <<< 3850) + (10 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P195 : Nat := (4 <<< 1260) + (12 <<< 1330) + (9 <<< 1400) + (4 <<< 2520) + (22 <<< 2590) + (24 <<< 2660) + (1 <<< 3780) + (8 <<< 3850) + (16 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P196 : Nat := (4 <<< 1260) + (12 <<< 1330) + (9 <<< 1400) + (5 <<< 2520) + (24 <<< 2590) + (26 <<< 2660) + (1 <<< 3780) + (8 <<< 3850) + (17 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def P197 : Nat := (4 <<< 1260) + (12 <<< 1330) + (9 <<< 1400) + (4 <<< 2520) + (24 <<< 2590) + (26 <<< 2660) + (1 <<< 3780) + (8 <<< 3850) + (18 <<< 3920)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F0 : Profile := [(0,[(1,P16,P19),(4,P6,P6),(7,P15,P15),(8,P19,P16),(11,P6,P6),(14,P15,P15)]),(1,[(0,P19,P16),(6,P13,P11),(10,P5,P5)]),(2,[(5,P0,P1)]),(3,[(4,P2,P2),(8,P4,P3)]),(4,[(0,P6,P6),(3,P2,P2),(10,P2,P2)]),(5,[(2,P1,P0)]),(6,[(1,P11,P13),(8,P12,P10)]),(7,[(0,P15,P15),(10,P5,P5)]),(8,[(0,P16,P19),(3,P3,P4),(6,P10,P12),(10,P5,P5),(13,P10,P12)]),(9,[(12,P12,P10)]),(10,[(1,P5,P5),(4,P2,P2),(7,P5,P5),(8,P5,P5),(11,P15,P15),(14,P5,P5)]),(11,[(0,P6,P6),(10,P15,P15)]),(12,[(9,P10,P12)]),(13,[(8,P12,P10)]),(14,[(0,P15,P15),(10,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f0e : profile (byFace 0) = F0 := by
  rw [o0_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F1 : Profile := [(0,[(0,P16,P19),(3,P5,P5),(13,P11,P13)]),(1,[(2,P4,P3),(9,P3,P4)]),(2,[(1,P3,P4)]),(3,[(0,P5,P5)]),(4,[(9,P0,P1)]),(6,[(0,P10,P12)]),(7,[(9,P3,P4)]),(8,[(9,P3,P4)]),(9,[(11,P10,P12)]),(10,[(0,P3,P4),(13,P3,P4)]),(11,[(9,P11,P13)]),(13,[(0,P10,P12)]),(14,[(9,P3,P4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f1e : profile (byFace 1) = F1 := by
  rw [o1_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F2 : Profile := [(0,[(12,P1,P0)]),(1,[(8,P4,P3)]),(4,[(1,P10,P12),(8,P13,P11)]),(5,[(0,P12,P10)]),(7,[(8,P4,P3)]),(8,[(8,P4,P3)]),(10,[(12,P4,P3)]),(11,[(8,P1,P0)]),(14,[(8,P4,P3)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f2e : profile (byFace 2) = F2 := by
  rw [o2_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F3 : Profile := [(0,[(1,P3,P4),(11,P2,P2)]),(1,[(0,P5,P5)]),(4,[(0,P15,P15),(3,P5,P5)]),(5,[(2,P4,P3)]),(6,[(1,P3,P4)]),(7,[(0,P5,P5)]),(8,[(0,P5,P5)]),(10,[(11,P5,P5)]),(11,[(0,P2,P2)]),(14,[(0,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f3e : profile (byFace 3) = F3 := by
  rw [o3_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F4 : Profile := [(0,[(0,P6,P6),(3,P2,P2),(10,P2,P2)]),(1,[(2,P1,P0)]),(2,[(1,P11,P13),(8,P12,P10)]),(3,[(0,P15,P15),(10,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f4e : profile (byFace 4) = F4 := by
  rw [o4_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F5 : Profile := [(0,[(9,P0,P1)]),(2,[(0,P10,P12)]),(3,[(9,P3,P4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f5e : profile (byFace 5) = F5 := by
  rw [o5_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F6 : Profile := [(0,[(1,P10,P12),(8,P13,P11)]),(1,[(0,P12,P10)]),(3,[(8,P4,P3)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f6e : profile (byFace 6) = F6 := by
  rw [o6_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F7 : Profile := [(0,[(0,P15,P15),(3,P5,P5)]),(1,[(2,P4,P3)]),(2,[(1,P3,P4)]),(3,[(0,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f7e : profile (byFace 7) = F7 := by
  rw [o7_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F8 : Profile := [(0,[(0,P19,P16),(3,P5,P5),(6,P12,P10),(10,P4,P3),(13,P12,P10)]),(1,[(2,P4,P3)]),(2,[(1,P3,P4)]),(3,[(0,P5,P5)]),(9,[(1,P4,P3),(4,P1,P0),(7,P4,P3),(8,P4,P3),(11,P13,P11),(14,P4,P3)]),(11,[(9,P12,P10)]),(13,[(0,P13,P11),(10,P4,P3)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f8e : profile (byFace 8) = F8 := by
  rw [o8_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F9 : Profile := [(0,[(5,P10,P12)]),(1,[(4,P12,P10)]),(8,[(1,P3,P4),(4,P11,P13),(7,P3,P4),(8,P3,P4),(11,P0,P1),(14,P3,P4)]),(12,[(0,P0,P1),(10,P3,P4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f9e : profile (byFace 9) = F9 := by
  rw [o9_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F10 : Profile := [(0,[(1,P5,P5),(4,P15,P15),(7,P5,P5),(8,P5,P5),(11,P2,P2),(14,P5,P5)]),(1,[(0,P4,P3),(6,P4,P3)]),(2,[(5,P3,P4)]),(3,[(4,P5,P5)]),(11,[(0,P2,P2),(10,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f10e : profile (byFace 10) = F10 := by
  rw [o10_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F11 : Profile := [(0,[(0,P6,P6),(3,P15,P15)]),(1,[(2,P13,P11)]),(2,[(1,P0,P1)]),(3,[(0,P2,P2)]),(8,[(2,P10,P12)]),(10,[(0,P2,P2),(3,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f11e : profile (byFace 11) = F11 := by
  rw [o11_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F12 : Profile := [(0,[(2,P12,P10)]),(9,[(0,P1,P0),(3,P4,P3)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f12e : profile (byFace 12) = F12 := by
  rw [o12_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F13 : Profile := [(0,[(1,P10,P12)]),(1,[(0,P12,P10)]),(8,[(0,P11,P13),(3,P3,P4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f13e : profile (byFace 13) = F13 := by
  rw [o13_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def F14 : Profile := [(0,[(0,P15,P15),(3,P5,P5)]),(1,[(2,P4,P3)]),(2,[(1,P3,P4)]),(3,[(0,P5,P5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem f14e : profile (byFace 14) = F14 := by
  rw [o14_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D0 : List Entry := [(0,P194,P194),(3,P99,P116),(6,P180,P179),(10,P141,P141),(13,P159,P173),(16,P192,P192),(19,P136,P126),(22,P189,P178),(23,P196,P182),(26,P140,P131),(29,P189,P178),(32,P4,P4),(45,P116,P99),(48,P34,P34),(51,P84,P84),(55,P52,P38),(58,P84,P84),(61,P126,P136),(64,P73,P73),(67,P124,P124),(68,P137,P127),(71,P78,P78),(74,P124,P124),(80,P4,P4),(90,P179,P180),(93,P84,P84),(96,P158,P158),(100,P111,P112),(103,P145,P145),(106,P178,P189),(109,P124,P124),(112,P170,P170),(113,P189,P178),(116,P130,P130),(119,P170,P170),(121,P182,P196),(124,P127,P137),(127,P178,P189),(128,P193,P193),(131,P131,P140),(134,P178,P189),(144,P145,P145),(150,P141,P141),(153,P38,P52),(156,P112,P111),(160,P171,P171),(163,P86,P105),(166,P131,P140),(169,P78,P78),(172,P130,P130),(173,P140,P131),(176,P172,P172),(179,P130,P130),(192,P145,P145),(195,P173,P159),(198,P84,P84),(201,P145,P145),(205,P105,P86),(208,P145,P145),(211,P178,P189),(214,P124,P124),(217,P170,P170),(218,P189,P178),(221,P130,P130),(224,P170,P170)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e0 : domino (profile (byFace 0)) (profile (byFace 0)) = D0 := by
  rw [f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D1 : List Entry := [(2,P115,P98),(9,P120,P94),(15,P195,P181),(18,P133,P119),(21,P184,P154),(25,P132,P92),(28,P184,P154),(60,P136,P126),(63,P68,P68),(66,P120,P94),(70,P65,P44),(73,P120,P94),(76,P12,P12),(92,P85,P85),(105,P187,P176),(108,P113,P113),(111,P165,P150),(115,P109,P90),(118,P165,P150),(120,P190,P191),(123,P119,P133),(126,P173,P159),(130,P117,P100),(133,P173,P159),(152,P50,P35),(159,P165,P150),(165,P135,P125),(168,P68,P68),(171,P120,P94),(175,P65,P44),(178,P120,P94),(181,P84,P84),(184,P30,P30),(187,P84,P84),(188,P84,P84),(191,P146,P146),(194,P84,P84),(210,P187,P176),(213,P113,P113),(216,P165,P150),(220,P109,P90),(223,P165,P150)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e1 : domino (profile (byFace 0)) (profile (byFace 1)) = D1 := by
  rw [f0e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D2 : List Entry := [(1,P98,P115),(4,P179,P180),(7,P98,P115),(8,P98,P115),(11,P46,P58),(14,P98,P115),(20,P159,P173),(46,P30,P30),(49,P85,P85),(52,P30,P30),(53,P30,P30),(56,P12,P12),(59,P30,P30),(65,P94,P120),(91,P84,P84),(94,P157,P157),(97,P84,P84),(98,P84,P84),(101,P30,P30),(104,P84,P84),(110,P150,P165),(125,P154,P184),(135,P30,P30),(145,P84,P84),(151,P35,P50),(154,P111,P112),(157,P35,P50),(158,P35,P50),(161,P14,P21),(164,P35,P50),(170,P94,P120),(196,P84,P84),(199,P146,P146),(202,P84,P84),(203,P84,P84),(206,P30,P30),(209,P84,P84),(215,P150,P165)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e2 : domino (profile (byFace 0)) (profile (byFace 2)) = D2 := by
  rw [f0e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D3 : List Entry := [(0,P116,P99),(6,P115,P98),(10,P68,P68),(16,P133,P119),(19,P187,P176),(22,P133,P119),(23,P133,P119),(26,P71,P59),(29,P133,P119),(61,P68,P68),(64,P124,P124),(67,P68,P68),(68,P68,P68),(71,P24,P24),(74,P68,P68),(80,P12,P12),(90,P85,P85),(96,P85,P85),(106,P113,P113),(109,P169,P169),(112,P113,P113),(113,P113,P113),(116,P56,P56),(119,P113,P113),(121,P119,P133),(124,P177,P188),(127,P119,P133),(128,P119,P133),(131,P59,P71),(134,P119,P133),(150,P66,P57),(156,P50,P35),(160,P113,P113),(166,P68,P68),(169,P123,P123),(172,P68,P68),(173,P68,P68),(176,P24,P24),(179,P68,P68),(211,P113,P113),(214,P169,P169),(217,P113,P113),(218,P113,P113),(221,P56,P56),(224,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e3 : domino (profile (byFace 0)) (profile (byFace 3)) = D3 := by
  rw [f0e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D4 : List Entry := [(2,P180,P179),(15,P136,P126),(18,P189,P178),(47,P84,P84),(60,P73,P73),(63,P124,P124),(76,P4,P4),(92,P158,P158),(105,P124,P124),(108,P170,P170),(120,P127,P137),(123,P178,P189),(152,P112,P111),(165,P78,P78),(168,P130,P130),(197,P145,P145),(210,P124,P124),(213,P170,P170)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e4 : domino (profile (byFace 0)) (profile (byFace 4)) = D4 := by
  rw [f0e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D5 : List Entry := [(17,P184,P154),(62,P120,P94),(107,P165,P150),(122,P173,P159),(167,P120,P94),(180,P30,P30),(183,P84,P84),(212,P165,P150)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e5 : domino (profile (byFace 0)) (profile (byFace 5)) = D5 := by
  rw [f0e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D6 : List Entry := [(0,P179,P180),(3,P98,P115),(16,P159,P173),(45,P85,P85),(48,P30,P30),(61,P94,P120),(90,P157,P157),(93,P84,P84),(106,P150,P165),(121,P154,P184),(150,P111,P112),(153,P35,P50),(166,P94,P120),(195,P146,P146),(198,P84,P84),(211,P150,P165)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e6 : domino (profile (byFace 0)) (profile (byFace 6)) = D6 := by
  rw [f0e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D7 : List Entry := [(2,P115,P98),(15,P187,P176),(18,P133,P119),(60,P124,P124),(63,P68,P68),(76,P12,P12),(92,P85,P85),(105,P169,P169),(108,P113,P113),(120,P177,P188),(123,P119,P133),(152,P50,P35),(165,P123,P123),(168,P68,P68),(210,P169,P169),(213,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e7 : domino (profile (byFace 0)) (profile (byFace 7)) = D7 := by
  rw [f0e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D8 : List Entry := [(2,P115,P98),(9,P102,P138),(15,P190,P191),(18,P133,P119),(28,P161,P175),(54,P32,P33),(60,P127,P137),(63,P68,P68),(73,P96,P122),(76,P12,P12),(92,P85,P85),(99,P87,P107),(105,P177,P188),(108,P113,P113),(118,P152,P167),(120,P183,P197),(123,P119,P133),(133,P156,P186),(152,P50,P35),(159,P153,P168),(165,P128,P139),(168,P68,P68),(178,P97,P129),(191,P142,P162),(204,P84,P84),(210,P177,P188),(213,P113,P113),(223,P152,P167)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e8 : domino (profile (byFace 0)) (profile (byFace 8)) = D8 := by
  rw [f0e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D9 : List Entry := [(1,P94,P120),(8,P138,P102),(27,P75,P45),(30,P30,P30),(46,P35,P50),(53,P62,P39),(72,P25,P18),(98,P106,P88),(117,P64,P43),(132,P69,P47),(151,P35,P50),(158,P80,P48),(177,P110,P91),(203,P103,P82),(222,P64,P43)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e9 : domino (profile (byFace 0)) (profile (byFace 9)) = D9 := by
  rw [f0e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D10 : List Entry := [(0,P141,P141),(3,P68,P68),(16,P101,P118),(26,P77,P70),(32,P12,P12),(45,P66,P57),(48,P22,P22),(61,P44,P65),(71,P26,P26),(90,P111,P112),(106,P90,P109),(116,P67,P67),(121,P93,P134),(131,P70,P77),(150,P81,P81),(153,P22,P22),(166,P44,P65),(176,P114,P114),(195,P105,P86),(211,P90,P109),(221,P67,P67)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e10 : domino (profile (byFace 0)) (profile (byFace 10)) = D10 := by
  rw [f0e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D11 : List Entry := [(2,P58,P46),(15,P135,P125),(18,P71,P59),(25,P71,P59),(60,P78,P78),(63,P24,P24),(70,P26,P26),(76,P31,P31),(83,P49,P27),(92,P31,P31),(105,P123,P123),(108,P56,P56),(115,P56,P56),(120,P128,P139),(123,P59,P71),(130,P60,P76),(152,P21,P14),(165,P72,P72),(168,P24,P24),(175,P24,P24),(210,P123,P123),(213,P56,P56),(220,P56,P56)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e11 : domino (profile (byFace 0)) (profile (byFace 11)) = D11 := by
  rw [f0e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D12 : List Entry := [(24,P46,P58),(69,P18,P25),(75,P30,P30),(114,P37,P53),(129,P40,P74),(174,P17,P23),(219,P37,P53)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e12 : domino (profile (byFace 0)) (profile (byFace 12)) = D12 := by
  rw [f0e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D13 : List Entry := [(0,P173,P159),(16,P159,P173),(23,P185,P155),(61,P94,P120),(68,P122,P96),(90,P146,P146),(106,P150,P165),(113,P166,P151),(121,P154,P184),(128,P174,P160),(150,P105,P86),(166,P94,P120),(173,P121,P95),(211,P150,P165),(218,P166,P151)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e13 : domino (profile (byFace 0)) (profile (byFace 13)) = D13 := by
  rw [f0e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D14 : List Entry := [(2,P115,P98),(15,P187,P176),(18,P133,P119),(60,P124,P124),(63,P68,P68),(76,P12,P12),(92,P85,P85),(105,P169,P169),(108,P113,P113),(120,P177,P188),(123,P119,P133),(152,P50,P35),(165,P123,P123),(168,P68,P68),(210,P169,P169),(213,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e14 : domino (profile (byFace 0)) (profile (byFace 14)) = D14 := by
  rw [f0e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D15 : List Entry := [(1,P181,P195),(4,P126,P136),(7,P176,P187),(8,P191,P190),(11,P125,P135),(14,P176,P187),(20,P12,P12),(27,P84,P84),(30,P98,P115),(36,P85,P85),(40,P35,P50),(46,P119,P133),(49,P68,P68),(52,P113,P113),(53,P133,P119),(56,P68,P68),(59,P113,P113),(72,P30,P30),(91,P154,P184),(94,P94,P120),(97,P150,P165),(98,P159,P173),(101,P94,P120),(104,P150,P165),(117,P84,P84),(132,P84,P84),(135,P94,P120),(145,P150,P165),(151,P92,P132),(154,P44,P65),(157,P90,P109),(158,P100,P117),(161,P44,P65),(164,P90,P109),(177,P146,P146),(196,P154,P184),(199,P94,P120),(202,P150,P165),(203,P159,P173),(206,P94,P120),(209,P150,P165),(222,P84,P84)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e15 : domino (profile (byFace 1)) (profile (byFace 0)) = D15 := by
  rw [f1e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D16 : List Entry := [(0,P192,P192),(3,P119,P133),(6,P173,P159),(10,P118,P101),(13,P173,P159),(16,P41,P41),(19,P12,P12),(22,P30,P30),(23,P30,P30),(26,P85,P85),(29,P30,P30),(32,P30,P30),(45,P133,P119),(48,P54,P54),(51,P105,P86),(55,P50,P35),(58,P105,P86),(61,P12,P12),(64,P4,P4),(67,P12,P12),(68,P12,P12),(71,P31,P31),(74,P12,P12),(90,P159,P173),(93,P86,P105),(96,P145,P145),(100,P84,P84),(103,P145,P145),(106,P30,P30),(109,P12,P12),(112,P30,P30),(113,P30,P30),(116,P85,P85),(119,P30,P30),(121,P30,P30),(124,P12,P12),(127,P30,P30),(128,P30,P30),(131,P85,P85),(134,P30,P30),(144,P145,P145),(150,P101,P118),(153,P35,P50),(156,P84,P84),(160,P41,P41),(163,P84,P84),(166,P85,P85),(169,P31,P31),(172,P85,P85),(173,P85,P85),(176,P147,P147),(179,P85,P85),(195,P159,P173),(198,P86,P105),(201,P145,P145),(205,P84,P84),(208,P145,P145),(211,P30,P30),(214,P12,P12),(217,P30,P30),(218,P30,P30),(221,P85,P85),(224,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e16 : domino (profile (byFace 1)) (profile (byFace 1)) = D16 := by
  rw [f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D17 : List Entry := [(5,P154,P184),(34,P84,P84),(50,P86,P105),(95,P142,P162),(155,P82,P103),(200,P142,P162)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e17 : domino (profile (byFace 1)) (profile (byFace 2)) = D17 := by
  rw [f1e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D18 : List Entry := [(1,P119,P133),(4,P178,P189),(7,P119,P133),(8,P119,P133),(11,P59,P71),(14,P119,P133),(20,P30,P30),(30,P30,P30),(36,P30,P30),(46,P54,P54),(49,P113,P113),(52,P54,P54),(53,P54,P54),(56,P22,P22),(59,P54,P54),(91,P86,P105),(94,P150,P165),(97,P86,P105),(98,P86,P105),(101,P35,P50),(104,P86,P105),(135,P35,P50),(145,P86,P105),(151,P35,P50),(154,P90,P109),(157,P35,P50),(158,P35,P50),(161,P14,P21),(164,P35,P50),(196,P86,P105),(199,P150,P165),(202,P86,P105),(203,P86,P105),(206,P35,P50),(209,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e18 : domino (profile (byFace 1)) (profile (byFace 3)) = D18 := by
  rw [f1e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D19 : List Entry := [(0,P126,P136),(3,P176,P187),(16,P12,P12),(32,P85,P85),(45,P68,P68),(48,P113,P113),(90,P94,P120),(93,P150,P165),(150,P44,P65),(153,P90,P109),(195,P94,P120),(198,P150,P165)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e19 : domino (profile (byFace 1)) (profile (byFace 4)) = D19 := by
  rw [f1e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D20 : List Entry := [(2,P173,P159),(15,P12,P12),(18,P30,P30),(47,P105,P86),(60,P4,P4),(63,P12,P12),(92,P145,P145),(105,P12,P12),(108,P30,P30),(120,P12,P12),(123,P30,P30),(152,P84,P84),(165,P31,P31),(168,P85,P85),(197,P145,P145),(210,P12,P12),(213,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e20 : domino (profile (byFace 1)) (profile (byFace 5)) = D20 := by
  rw [f1e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D21 : List Entry := [(1,P154,P184),(30,P84,P84),(46,P86,P105),(91,P142,P162),(151,P82,P103),(196,P142,P162)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e21 : domino (profile (byFace 1)) (profile (byFace 6)) = D21 := by
  rw [f1e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D22 : List Entry := [(0,P178,P189),(3,P119,P133),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54),(90,P150,P165),(93,P86,P105),(150,P90,P109),(153,P35,P50),(195,P150,P165),(198,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e22 : domino (profile (byFace 1)) (profile (byFace 7)) = D22 := by
  rw [f1e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D23 : List Entry := [(0,P182,P196),(3,P119,P133),(13,P155,P185),(16,P30,P30),(26,P82,P103),(32,P30,P30),(39,P27,P49),(45,P119,P133),(48,P54,P54),(58,P89,P108),(71,P27,P49),(90,P154,P184),(93,P86,P105),(103,P143,P163),(116,P82,P103),(131,P82,P103),(144,P143,P163),(150,P93,P134),(153,P35,P50),(163,P83,P104),(176,P143,P163),(195,P154,P184),(198,P86,P105),(208,P143,P163),(221,P82,P103)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e23 : domino (profile (byFace 1)) (profile (byFace 8)) = D23 := by
  rw [f1e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D24 : List Entry := [(12,P58,P46),(38,P30,P30),(57,P21,P14),(102,P30,P30),(143,P30,P30),(162,P12,P12),(207,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e24 : domino (profile (byFace 1)) (profile (byFace 9)) = D24 := by
  rw [f1e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D25 : List Entry := [(1,P92,P132),(11,P59,P71),(30,P35,P50),(46,P35,P50),(56,P22,P22),(91,P82,P103),(101,P35,P50),(135,P35,P50),(151,P27,P49),(161,P14,P21),(196,P82,P103),(206,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e25 : domino (profile (byFace 1)) (profile (byFace 10)) = D25 := by
  rw [f1e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D26 : List Entry := [(0,P131,P140),(3,P59,P71),(10,P70,P77),(16,P85,P85),(23,P103,P82),(32,P12,P12),(45,P68,P68),(48,P22,P22),(55,P22,P22),(90,P94,P120),(93,P35,P50),(100,P35,P50),(150,P44,P65),(153,P14,P21),(160,P14,P21),(195,P94,P120),(198,P35,P50),(205,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e26 : domino (profile (byFace 1)) (profile (byFace 11)) = D26 := by
  rw [f1e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D27 : List Entry := [(9,P45,P75),(15,P84,P84),(54,P14,P21),(99,P27,P49),(159,P10,P20),(204,P27,P49)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e27 : domino (profile (byFace 1)) (profile (byFace 12)) = D27 := by
  rw [f1e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D28 : List Entry := [(1,P154,P184),(8,P175,P161),(30,P84,P84),(46,P86,P105),(53,P108,P89),(91,P142,P162),(98,P146,P146),(151,P82,P103),(158,P85,P85),(196,P142,P162),(203,P146,P146)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e28 : domino (profile (byFace 1)) (profile (byFace 13)) = D28 := by
  rw [f1e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D29 : List Entry := [(0,P178,P189),(3,P119,P133),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54),(90,P150,P165),(93,P86,P105),(150,P90,P109),(153,P35,P50),(195,P150,P165),(198,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e29 : domino (profile (byFace 1)) (profile (byFace 14)) = D29 := by
  rw [f1e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D30 : List Entry := [(9,P30,P30),(15,P115,P98),(18,P30,P30),(21,P84,P84),(25,P50,P35),(28,P84,P84),(60,P180,P179),(63,P85,P85),(66,P157,P157),(70,P112,P111),(73,P146,P146),(76,P173,P159),(79,P120,P94),(82,P165,P150),(83,P184,P154),(86,P120,P94),(89,P165,P150),(105,P115,P98),(108,P30,P30),(111,P84,P84),(115,P50,P35),(118,P84,P84),(120,P115,P98),(123,P30,P30),(126,P84,P84),(130,P50,P35),(133,P84,P84),(159,P84,P84),(165,P58,P46),(168,P12,P12),(171,P30,P30),(175,P21,P14),(178,P30,P30),(210,P115,P98),(213,P30,P30),(216,P84,P84),(220,P50,P35),(223,P84,P84)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e30 : domino (profile (byFace 2)) (profile (byFace 0)) = D30 := by
  rw [f2e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D31 : List Entry := [(62,P84,P84),(75,P184,P154),(78,P105,P86),(81,P162,P142),(85,P103,P82),(88,P162,P142)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e31 : domino (profile (byFace 2)) (profile (byFace 1)) = D31 := by
  rw [f2e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D32 : List Entry := [(0,P4,P4),(10,P12,P12),(16,P30,P30),(19,P85,P85),(22,P30,P30),(23,P30,P30),(26,P12,P12),(29,P30,P30),(61,P85,P85),(64,P158,P158),(67,P85,P85),(68,P85,P85),(71,P31,P31),(74,P85,P85),(80,P145,P145),(106,P30,P30),(109,P85,P85),(112,P30,P30),(113,P30,P30),(116,P12,P12),(119,P30,P30),(121,P30,P30),(124,P85,P85),(127,P30,P30),(128,P30,P30),(131,P12,P12),(134,P30,P30),(150,P12,P12),(160,P30,P30),(166,P12,P12),(169,P31,P31),(172,P12,P12),(173,P12,P12),(176,P4,P4),(179,P12,P12),(211,P30,P30),(214,P85,P85),(217,P30,P30),(218,P30,P30),(221,P12,P12),(224,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e32 : domino (profile (byFace 2)) (profile (byFace 2)) = D32 := by
  rw [f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D33 : List Entry := [(60,P84,P84),(66,P84,P84),(76,P105,P86),(79,P165,P150),(82,P105,P86),(83,P105,P86),(86,P50,P35),(89,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e33 : domino (profile (byFace 2)) (profile (byFace 3)) = D33 := by
  rw [f2e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D34 : List Entry := [(17,P84,P84),(62,P157,P157),(75,P120,P94),(78,P165,P150),(107,P84,P84),(122,P84,P84),(167,P30,P30),(212,P84,P84)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e34 : domino (profile (byFace 2)) (profile (byFace 4)) = D34 := by
  rw [f2e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D35 : List Entry := [(77,P162,P142)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e35 : domino (profile (byFace 2)) (profile (byFace 5)) = D35 := by
  rw [f2e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D36 : List Entry := [(15,P85,P85),(18,P30,P30),(60,P158,P158),(63,P85,P85),(76,P145,P145),(105,P85,P85),(108,P30,P30),(120,P85,P85),(123,P30,P30),(165,P31,P31),(168,P12,P12),(210,P85,P85),(213,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e36 : domino (profile (byFace 2)) (profile (byFace 6)) = D36 := by
  rw [f2e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D37 : List Entry := [(62,P84,P84),(75,P165,P150),(78,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e37 : domino (profile (byFace 2)) (profile (byFace 7)) = D37 := by
  rw [f2e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D38 : List Entry := [(24,P30,P30),(62,P84,P84),(69,P88,P106),(75,P173,P159),(78,P105,P86),(88,P146,P146),(114,P30,P30),(129,P30,P30),(174,P12,P12),(219,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e38 : domino (profile (byFace 2)) (profile (byFace 8)) = D38 := by
  rw [f2e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D39 : List Entry := [(23,P49,P27),(68,P107,P87),(87,P49,P27),(113,P49,P27),(128,P49,P27),(173,P20,P10),(218,P49,P27)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e39 : domino (profile (byFace 2)) (profile (byFace 9)) = D39 := by
  rw [f2e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D40 : List Entry := [(15,P50,P35),(60,P112,P111),(76,P84,P84),(86,P50,P35),(105,P50,P35),(120,P50,P35),(165,P21,P14),(210,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e40 : domino (profile (byFace 2)) (profile (byFace 10)) = D40 := by
  rw [f2e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D41 : List Entry := [(62,P30,P30),(75,P120,P94),(78,P50,P35),(85,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e41 : domino (profile (byFace 2)) (profile (byFace 11)) = D41 := by
  rw [f2e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D42 : List Entry := [(84,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e42 : domino (profile (byFace 2)) (profile (byFace 12)) = D42 := by
  rw [f2e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D43 : List Entry := [(60,P145,P145),(76,P145,P145),(83,P163,P143)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e43 : domino (profile (byFace 2)) (profile (byFace 13)) = D43 := by
  rw [f2e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D44 : List Entry := [(62,P84,P84),(75,P165,P150),(78,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e44 : domino (profile (byFace 2)) (profile (byFace 14)) = D44 := by
  rw [f2e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D45 : List Entry := [(0,P99,P116),(6,P85,P85),(10,P57,P66),(16,P119,P133),(19,P68,P68),(22,P113,P113),(23,P133,P119),(26,P68,P68),(29,P113,P113),(61,P176,P187),(64,P124,P124),(67,P169,P169),(68,P188,P177),(71,P123,P123),(74,P169,P169),(80,P12,P12),(90,P98,P115),(96,P85,P85),(100,P35,P50),(106,P119,P133),(109,P68,P68),(112,P113,P113),(113,P133,P119),(116,P68,P68),(119,P113,P113),(121,P119,P133),(124,P68,P68),(127,P113,P113),(128,P133,P119),(131,P68,P68),(134,P113,P113),(150,P68,P68),(160,P113,P113),(166,P59,P71),(169,P24,P24),(172,P56,P56),(173,P71,P59),(176,P24,P24),(179,P56,P56),(211,P119,P133),(214,P68,P68),(217,P113,P113),(218,P133,P119),(221,P68,P68),(224,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e45 : domino (profile (byFace 3)) (profile (byFace 0)) = D45 := by
  rw [f3e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D46 : List Entry := [(2,P30,P30),(9,P50,P35),(15,P133,P119),(18,P54,P54),(21,P105,P86),(25,P50,P35),(28,P105,P86),(60,P189,P178),(63,P113,P113),(66,P165,P150),(70,P109,P90),(73,P165,P150),(76,P30,P30),(92,P30,P30),(105,P133,P119),(108,P54,P54),(111,P105,P86),(115,P50,P35),(118,P105,P86),(120,P133,P119),(123,P54,P54),(126,P105,P86),(130,P50,P35),(133,P105,P86),(159,P105,P86),(165,P71,P59),(168,P22,P22),(171,P50,P35),(175,P21,P14),(178,P50,P35),(210,P133,P119),(213,P54,P54),(216,P105,P86),(220,P50,P35),(223,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e46 : domino (profile (byFace 3)) (profile (byFace 1)) = D46 := by
  rw [f3e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D47 : List Entry := [(4,P84,P84),(20,P86,P105),(65,P150,P165),(94,P84,P84),(110,P86,P105),(125,P86,P105),(170,P35,P50),(215,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e47 : domino (profile (byFace 3)) (profile (byFace 2)) = D47 := by
  rw [f3e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D48 : List Entry := [(0,P34,P34),(6,P30,P30),(10,P22,P22),(16,P54,P54),(19,P113,P113),(22,P54,P54),(23,P54,P54),(26,P22,P22),(29,P54,P54),(61,P113,P113),(64,P170,P170),(67,P113,P113),(68,P113,P113),(71,P56,P56),(74,P113,P113),(80,P30,P30),(90,P30,P30),(96,P30,P30),(106,P54,P54),(109,P113,P113),(112,P54,P54),(113,P54,P54),(116,P22,P22),(119,P54,P54),(121,P54,P54),(124,P113,P113),(127,P54,P54),(128,P54,P54),(131,P22,P22),(134,P54,P54),(150,P22,P22),(160,P54,P54),(166,P22,P22),(169,P56,P56),(172,P22,P22),(173,P22,P22),(176,P9,P9),(179,P22,P22),(211,P54,P54),(214,P113,P113),(217,P54,P54),(218,P54,P54),(221,P22,P22),(224,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e48 : domino (profile (byFace 3)) (profile (byFace 3)) = D48 := by
  rw [f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D49 : List Entry := [(2,P85,P85),(15,P68,P68),(18,P113,P113),(60,P124,P124),(63,P169,P169),(76,P12,P12),(92,P85,P85),(105,P68,P68),(108,P113,P113),(120,P68,P68),(123,P113,P113),(165,P24,P24),(168,P56,P56),(210,P68,P68),(213,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e49 : domino (profile (byFace 3)) (profile (byFace 4)) = D49 := by
  rw [f3e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D50 : List Entry := [(17,P105,P86),(62,P165,P150),(107,P105,P86),(122,P105,P86),(167,P50,P35),(212,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e50 : domino (profile (byFace 3)) (profile (byFace 5)) = D50 := by
  rw [f3e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D51 : List Entry := [(0,P84,P84),(16,P86,P105),(61,P150,P165),(90,P84,P84),(106,P86,P105),(121,P86,P105),(166,P35,P50),(211,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e51 : domino (profile (byFace 3)) (profile (byFace 6)) = D51 := by
  rw [f3e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D52 : List Entry := [(2,P30,P30),(15,P113,P113),(18,P54,P54),(60,P170,P170),(63,P113,P113),(76,P30,P30),(92,P30,P30),(105,P113,P113),(108,P54,P54),(120,P113,P113),(123,P54,P54),(165,P56,P56),(168,P22,P22),(210,P113,P113),(213,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e52 : domino (profile (byFace 3)) (profile (byFace 7)) = D52 := by
  rw [f3e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D53 : List Entry := [(2,P30,P30),(9,P39,P62),(15,P119,P133),(18,P54,P54),(28,P89,P108),(60,P178,P189),(63,P113,P113),(73,P151,P166),(76,P30,P30),(92,P30,P30),(99,P27,P49),(105,P119,P133),(108,P54,P54),(118,P89,P108),(120,P119,P133),(123,P54,P54),(133,P89,P108),(159,P89,P108),(165,P59,P71),(168,P22,P22),(178,P36,P51),(210,P119,P133),(213,P54,P54),(223,P89,P108)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e53 : domino (profile (byFace 3)) (profile (byFace 8)) = D53 := by
  rw [f3e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D54 : List Entry := [(8,P33,P32),(27,P21,P14),(72,P53,P37),(98,P30,P30),(117,P21,P14),(132,P21,P14),(158,P21,P14),(177,P8,P5),(222,P21,P14)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e54 : domino (profile (byFace 3)) (profile (byFace 9)) = D54 := by
  rw [f3e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D55 : List Entry := [(0,P38,P52),(16,P35,P50),(26,P22,P22),(61,P90,P109),(71,P56,P56),(90,P35,P50),(106,P35,P50),(116,P22,P22),(121,P35,P50),(131,P22,P22),(150,P22,P22),(166,P14,P21),(176,P9,P9),(211,P35,P50),(221,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e55 : domino (profile (byFace 3)) (profile (byFace 10)) = D55 := by
  rw [f3e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D56 : List Entry := [(2,P12,P12),(15,P68,P68),(18,P22,P22),(25,P22,P22),(60,P130,P130),(63,P56,P56),(70,P67,P67),(76,P85,P85),(83,P103,P82),(92,P12,P12),(105,P68,P68),(108,P22,P22),(115,P22,P22),(120,P68,P68),(123,P22,P22),(130,P22,P22),(165,P24,P24),(168,P9,P9),(175,P9,P9),(210,P68,P68),(213,P22,P22),(220,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e56 : domino (profile (byFace 3)) (profile (byFace 11)) = D56 := by
  rw [f3e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D57 : List Entry := [(24,P14,P21),(69,P43,P64),(75,P84,P84),(114,P14,P21),(129,P14,P21),(174,P5,P8),(219,P14,P21)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e57 : domino (profile (byFace 3)) (profile (byFace 12)) = D57 := by
  rw [f3e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D58 : List Entry := [(0,P84,P84),(16,P86,P105),(23,P108,P89),(61,P150,P165),(68,P167,P152),(90,P84,P84),(106,P86,P105),(113,P108,P89),(121,P86,P105),(128,P108,P89),(166,P35,P50),(173,P51,P36),(211,P86,P105),(218,P108,P89)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e58 : domino (profile (byFace 3)) (profile (byFace 13)) = D58 := by
  rw [f3e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D59 : List Entry := [(2,P30,P30),(15,P113,P113),(18,P54,P54),(60,P170,P170),(63,P113,P113),(76,P30,P30),(92,P30,P30),(105,P113,P113),(108,P54,P54),(120,P113,P113),(123,P54,P54),(165,P56,P56),(168,P22,P22),(210,P113,P113),(213,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e59 : domino (profile (byFace 3)) (profile (byFace 14)) = D59 := by
  rw [f3e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D60 : List Entry := [(1,P126,P136),(4,P73,P73),(7,P124,P124),(8,P137,P127),(11,P78,P78),(14,P124,P124),(20,P4,P4),(30,P179,P180),(33,P84,P84),(36,P158,P158),(40,P111,P112),(43,P145,P145),(46,P178,P189),(49,P124,P124),(52,P170,P170),(53,P189,P178),(56,P130,P130),(59,P170,P170)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e60 : domino (profile (byFace 4)) (profile (byFace 0)) = D60 := by
  rw [f4e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D61 : List Entry := [(0,P136,P126),(3,P68,P68),(6,P120,P94),(10,P65,P44),(13,P120,P94),(16,P12,P12),(32,P85,P85),(45,P187,P176),(48,P113,P113),(51,P165,P150),(55,P109,P90),(58,P165,P150)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e61 : domino (profile (byFace 4)) (profile (byFace 1)) = D61 := by
  rw [f4e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D62 : List Entry := [(5,P94,P120),(31,P84,P84),(34,P157,P157),(37,P84,P84),(38,P84,P84),(41,P30,P30),(44,P84,P84),(50,P150,P165)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e62 : domino (profile (byFace 4)) (profile (byFace 2)) = D62 := by
  rw [f4e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D63 : List Entry := [(1,P68,P68),(4,P124,P124),(7,P68,P68),(8,P68,P68),(11,P24,P24),(14,P68,P68),(20,P12,P12),(30,P85,P85),(36,P85,P85),(46,P113,P113),(49,P169,P169),(52,P113,P113),(53,P113,P113),(56,P56,P56),(59,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e63 : domino (profile (byFace 4)) (profile (byFace 3)) = D63 := by
  rw [f4e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D64 : List Entry := [(0,P73,P73),(3,P124,P124),(16,P4,P4),(32,P158,P158),(45,P124,P124),(48,P170,P170)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e64 : domino (profile (byFace 4)) (profile (byFace 4)) = D64 := by
  rw [f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D65 : List Entry := [(2,P120,P94),(47,P165,P150)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e65 : domino (profile (byFace 4)) (profile (byFace 5)) = D65 := by
  rw [f4e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D66 : List Entry := [(1,P94,P120),(30,P157,P157),(33,P84,P84),(46,P150,P165)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e66 : domino (profile (byFace 4)) (profile (byFace 6)) = D66 := by
  rw [f4e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D67 : List Entry := [(0,P124,P124),(3,P68,P68),(16,P12,P12),(32,P85,P85),(45,P169,P169),(48,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e67 : domino (profile (byFace 4)) (profile (byFace 7)) = D67 := by
  rw [f4e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D68 : List Entry := [(0,P127,P137),(3,P68,P68),(13,P96,P122),(16,P12,P12),(32,P85,P85),(39,P87,P107),(45,P177,P188),(48,P113,P113),(58,P152,P167)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e68 : domino (profile (byFace 4)) (profile (byFace 8)) = D68 := by
  rw [f4e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D69 : List Entry := [(12,P25,P18),(38,P106,P88),(57,P64,P43)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e69 : domino (profile (byFace 4)) (profile (byFace 9)) = D69 := by
  rw [f4e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D70 : List Entry := [(1,P44,P65),(11,P26,P26),(30,P111,P112),(46,P90,P109),(56,P67,P67)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e70 : domino (profile (byFace 4)) (profile (byFace 10)) = D70 := by
  rw [f4e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D71 : List Entry := [(0,P78,P78),(3,P24,P24),(10,P26,P26),(16,P31,P31),(23,P49,P27),(32,P31,P31),(45,P123,P123),(48,P56,P56),(55,P56,P56)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e71 : domino (profile (byFace 4)) (profile (byFace 11)) = D71 := by
  rw [f4e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D72 : List Entry := [(9,P18,P25),(15,P30,P30),(54,P37,P53)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e72 : domino (profile (byFace 4)) (profile (byFace 12)) = D72 := by
  rw [f4e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D73 : List Entry := [(1,P94,P120),(8,P122,P96),(30,P146,P146),(46,P150,P165),(53,P166,P151)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e73 : domino (profile (byFace 4)) (profile (byFace 13)) = D73 := by
  rw [f4e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D74 : List Entry := [(0,P124,P124),(3,P68,P68),(16,P12,P12),(32,P85,P85),(45,P169,P169),(48,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e74 : domino (profile (byFace 4)) (profile (byFace 14)) = D74 := by
  rw [f4e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D75 : List Entry := [(12,P30,P30),(31,P154,P184),(34,P94,P120),(37,P150,P165),(38,P159,P173),(41,P94,P120),(44,P150,P165),(57,P84,P84)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e75 : domino (profile (byFace 5)) (profile (byFace 0)) = D75 := by
  rw [f5e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D76 : List Entry := [(1,P12,P12),(4,P4,P4),(7,P12,P12),(8,P12,P12),(11,P31,P31),(14,P12,P12),(30,P159,P173),(33,P86,P105),(36,P145,P145),(40,P84,P84),(43,P145,P145),(46,P30,P30),(49,P12,P12),(52,P30,P30),(53,P30,P30),(56,P85,P85),(59,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e76 : domino (profile (byFace 5)) (profile (byFace 1)) = D76 := by
  rw [f5e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D77 : List Entry := [(35,P142,P162)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e77 : domino (profile (byFace 5)) (profile (byFace 2)) = D77 := by
  rw [f5e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D78 : List Entry := [(31,P86,P105),(34,P150,P165),(37,P86,P105),(38,P86,P105),(41,P35,P50),(44,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e78 : domino (profile (byFace 5)) (profile (byFace 3)) = D78 := by
  rw [f5e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D79 : List Entry := [(30,P94,P120),(33,P150,P165)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e79 : domino (profile (byFace 5)) (profile (byFace 4)) = D79 := by
  rw [f5e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D80 : List Entry := [(0,P4,P4),(3,P12,P12),(32,P145,P145),(45,P12,P12),(48,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e80 : domino (profile (byFace 5)) (profile (byFace 5)) = D80 := by
  rw [f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D81 : List Entry := [(31,P142,P162)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e81 : domino (profile (byFace 5)) (profile (byFace 6)) = D81 := by
  rw [f5e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D82 : List Entry := [(30,P150,P165),(33,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e82 : domino (profile (byFace 5)) (profile (byFace 7)) = D82 := by
  rw [f5e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D83 : List Entry := [(11,P27,P49),(30,P154,P184),(33,P86,P105),(43,P143,P163),(56,P82,P103)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e83 : domino (profile (byFace 5)) (profile (byFace 8)) = D83 := by
  rw [f5e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D84 : List Entry := [(42,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e84 : domino (profile (byFace 5)) (profile (byFace 9)) = D84 := by
  rw [f5e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D85 : List Entry := [(31,P82,P103),(41,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e85 : domino (profile (byFace 5)) (profile (byFace 10)) = D85 := by
  rw [f5e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D86 : List Entry := [(30,P94,P120),(33,P35,P50),(40,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e86 : domino (profile (byFace 5)) (profile (byFace 11)) = D86 := by
  rw [f5e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D87 : List Entry := [(39,P27,P49)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e87 : domino (profile (byFace 5)) (profile (byFace 12)) = D87 := by
  rw [f5e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D88 : List Entry := [(31,P142,P162),(38,P146,P146)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e88 : domino (profile (byFace 5)) (profile (byFace 13)) = D88 := by
  rw [f5e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D89 : List Entry := [(30,P150,P165),(33,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e89 : domino (profile (byFace 5)) (profile (byFace 14)) = D89 := by
  rw [f5e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D90 : List Entry := [(0,P180,P179),(3,P85,P85),(6,P157,P157),(10,P112,P111),(13,P146,P146),(16,P173,P159),(19,P120,P94),(22,P165,P150),(23,P184,P154),(26,P120,P94),(29,P165,P150),(45,P115,P98),(48,P30,P30),(51,P84,P84),(55,P50,P35),(58,P84,P84)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e90 : domino (profile (byFace 6)) (profile (byFace 0)) = D90 := by
  rw [f6e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D91 : List Entry := [(2,P84,P84),(15,P184,P154),(18,P105,P86),(21,P162,P142),(25,P103,P82),(28,P162,P142)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e91 : domino (profile (byFace 6)) (profile (byFace 1)) = D91 := by
  rw [f6e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D92 : List Entry := [(1,P85,P85),(4,P158,P158),(7,P85,P85),(8,P85,P85),(11,P31,P31),(14,P85,P85),(20,P145,P145),(46,P30,P30),(49,P85,P85),(52,P30,P30),(53,P30,P30),(56,P12,P12),(59,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e92 : domino (profile (byFace 6)) (profile (byFace 2)) = D92 := by
  rw [f6e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D93 : List Entry := [(0,P84,P84),(6,P84,P84),(16,P105,P86),(19,P165,P150),(22,P105,P86),(23,P105,P86),(26,P50,P35),(29,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e93 : domino (profile (byFace 6)) (profile (byFace 3)) = D93 := by
  rw [f6e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D94 : List Entry := [(2,P157,P157),(15,P120,P94),(18,P165,P150),(47,P84,P84)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e94 : domino (profile (byFace 6)) (profile (byFace 4)) = D94 := by
  rw [f6e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D95 : List Entry := [(17,P162,P142)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e95 : domino (profile (byFace 6)) (profile (byFace 5)) = D95 := by
  rw [f6e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D96 : List Entry := [(0,P158,P158),(3,P85,P85),(16,P145,P145),(45,P85,P85),(48,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e96 : domino (profile (byFace 6)) (profile (byFace 6)) = D96 := by
  rw [f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D97 : List Entry := [(2,P84,P84),(15,P165,P150),(18,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e97 : domino (profile (byFace 6)) (profile (byFace 7)) = D97 := by
  rw [f6e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D98 : List Entry := [(2,P84,P84),(9,P88,P106),(15,P173,P159),(18,P105,P86),(28,P146,P146),(54,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e98 : domino (profile (byFace 6)) (profile (byFace 8)) = D98 := by
  rw [f6e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D99 : List Entry := [(8,P107,P87),(27,P49,P27),(53,P49,P27)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e99 : domino (profile (byFace 6)) (profile (byFace 9)) = D99 := by
  rw [f6e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D100 : List Entry := [(0,P112,P111),(16,P84,P84),(26,P50,P35),(45,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e100 : domino (profile (byFace 6)) (profile (byFace 10)) = D100 := by
  rw [f6e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D101 : List Entry := [(2,P30,P30),(15,P120,P94),(18,P50,P35),(25,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e101 : domino (profile (byFace 6)) (profile (byFace 11)) = D101 := by
  rw [f6e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D102 : List Entry := [(24,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e102 : domino (profile (byFace 6)) (profile (byFace 12)) = D102 := by
  rw [f6e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D103 : List Entry := [(0,P145,P145),(16,P145,P145),(23,P163,P143)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e103 : domino (profile (byFace 6)) (profile (byFace 13)) = D103 := by
  rw [f6e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D104 : List Entry := [(2,P84,P84),(15,P165,P150),(18,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e104 : domino (profile (byFace 6)) (profile (byFace 14)) = D104 := by
  rw [f6e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D105 : List Entry := [(1,P176,P187),(4,P124,P124),(7,P169,P169),(8,P188,P177),(11,P123,P123),(14,P169,P169),(20,P12,P12),(30,P98,P115),(36,P85,P85),(40,P35,P50),(46,P119,P133),(49,P68,P68),(52,P113,P113),(53,P133,P119),(56,P68,P68),(59,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e105 : domino (profile (byFace 7)) (profile (byFace 0)) = D105 := by
  rw [f7e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D106 : List Entry := [(0,P189,P178),(3,P113,P113),(6,P165,P150),(10,P109,P90),(13,P165,P150),(16,P30,P30),(32,P30,P30),(45,P133,P119),(48,P54,P54),(51,P105,P86),(55,P50,P35),(58,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e106 : domino (profile (byFace 7)) (profile (byFace 1)) = D106 := by
  rw [f7e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D107 : List Entry := [(5,P150,P165),(34,P84,P84),(50,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e107 : domino (profile (byFace 7)) (profile (byFace 2)) = D107 := by
  rw [f7e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D108 : List Entry := [(1,P113,P113),(4,P170,P170),(7,P113,P113),(8,P113,P113),(11,P56,P56),(14,P113,P113),(20,P30,P30),(30,P30,P30),(36,P30,P30),(46,P54,P54),(49,P113,P113),(52,P54,P54),(53,P54,P54),(56,P22,P22),(59,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e108 : domino (profile (byFace 7)) (profile (byFace 3)) = D108 := by
  rw [f7e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D109 : List Entry := [(0,P124,P124),(3,P169,P169),(16,P12,P12),(32,P85,P85),(45,P68,P68),(48,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e109 : domino (profile (byFace 7)) (profile (byFace 4)) = D109 := by
  rw [f7e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D110 : List Entry := [(2,P165,P150),(47,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e110 : domino (profile (byFace 7)) (profile (byFace 5)) = D110 := by
  rw [f7e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D111 : List Entry := [(1,P150,P165),(30,P84,P84),(46,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e111 : domino (profile (byFace 7)) (profile (byFace 6)) = D111 := by
  rw [f7e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D112 : List Entry := [(0,P170,P170),(3,P113,P113),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e112 : domino (profile (byFace 7)) (profile (byFace 7)) = D112 := by
  rw [f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D113 : List Entry := [(0,P178,P189),(3,P113,P113),(13,P151,P166),(16,P30,P30),(32,P30,P30),(39,P27,P49),(45,P119,P133),(48,P54,P54),(58,P89,P108)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e113 : domino (profile (byFace 7)) (profile (byFace 8)) = D113 := by
  rw [f7e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D114 : List Entry := [(12,P53,P37),(38,P30,P30),(57,P21,P14)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e114 : domino (profile (byFace 7)) (profile (byFace 9)) = D114 := by
  rw [f7e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D115 : List Entry := [(1,P90,P109),(11,P56,P56),(30,P35,P50),(46,P35,P50),(56,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e115 : domino (profile (byFace 7)) (profile (byFace 10)) = D115 := by
  rw [f7e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D116 : List Entry := [(0,P130,P130),(3,P56,P56),(10,P67,P67),(16,P85,P85),(23,P103,P82),(32,P12,P12),(45,P68,P68),(48,P22,P22),(55,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e116 : domino (profile (byFace 7)) (profile (byFace 11)) = D116 := by
  rw [f7e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D117 : List Entry := [(9,P43,P64),(15,P84,P84),(54,P14,P21)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e117 : domino (profile (byFace 7)) (profile (byFace 12)) = D117 := by
  rw [f7e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D118 : List Entry := [(1,P150,P165),(8,P167,P152),(30,P84,P84),(46,P86,P105),(53,P108,P89)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e118 : domino (profile (byFace 7)) (profile (byFace 13)) = D118 := by
  rw [f7e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D119 : List Entry := [(0,P170,P170),(3,P113,P113),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e119 : domino (profile (byFace 7)) (profile (byFace 14)) = D119 := by
  rw [f7e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D120 : List Entry := [(1,P191,P190),(4,P137,P127),(7,P188,P177),(8,P197,P183),(11,P139,P128),(14,P188,P177),(20,P12,P12),(30,P98,P115),(36,P85,P85),(40,P35,P50),(46,P119,P133),(49,P68,P68),(52,P113,P113),(53,P133,P119),(56,P68,P68),(59,P113,P113),(135,P138,P102),(138,P33,P32),(141,P107,P87),(145,P168,P153),(148,P84,P84),(177,P162,P142),(196,P175,P161),(199,P122,P96),(202,P167,P152),(203,P186,P156),(206,P129,P97),(209,P167,P152)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e120 : domino (profile (byFace 8)) (profile (byFace 0)) = D120 := by
  rw [f8e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D121 : List Entry := [(0,P196,P182),(3,P133,P119),(6,P184,P154),(10,P134,P93),(13,P184,P154),(16,P30,P30),(32,P30,P30),(45,P133,P119),(48,P54,P54),(51,P105,P86),(55,P50,P35),(58,P105,P86),(137,P49,P27),(144,P163,P143),(166,P103,P82),(169,P49,P27),(172,P103,P82),(173,P103,P82),(176,P163,P143),(179,P103,P82),(195,P185,P155),(198,P108,P89),(201,P163,P143),(205,P104,P83),(208,P163,P143)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e121 : domino (profile (byFace 8)) (profile (byFace 1)) = D121 := by
  rw [f8e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D122 : List Entry := [(5,P159,P173),(34,P84,P84),(50,P86,P105),(136,P30,P30),(139,P106,P88),(142,P30,P30),(143,P30,P30),(146,P12,P12),(149,P30,P30),(200,P146,P146)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e122 : domino (profile (byFace 8)) (profile (byFace 2)) = D122 := by
  rw [f8e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D123 : List Entry := [(1,P133,P119),(4,P189,P178),(7,P133,P119),(8,P133,P119),(11,P71,P59),(14,P133,P119),(20,P30,P30),(30,P30,P30),(36,P30,P30),(46,P54,P54),(49,P113,P113),(52,P54,P54),(53,P54,P54),(56,P22,P22),(59,P54,P54),(135,P62,P39),(141,P49,P27),(145,P108,P89),(196,P108,P89),(199,P166,P151),(202,P108,P89),(203,P108,P89),(206,P51,P36),(209,P108,P89)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e123 : domino (profile (byFace 8)) (profile (byFace 3)) = D123 := by
  rw [f8e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D124 : List Entry := [(0,P137,P127),(3,P188,P177),(16,P12,P12),(32,P85,P85),(45,P68,P68),(48,P113,P113),(137,P107,P87),(195,P122,P96),(198,P167,P152)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e124 : domino (profile (byFace 8)) (profile (byFace 4)) = D124 := by
  rw [f8e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D125 : List Entry := [(2,P184,P154),(47,P105,P86),(165,P49,P27),(168,P103,P82),(197,P163,P143)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e125 : domino (profile (byFace 8)) (profile (byFace 5)) = D125 := by
  rw [f8e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D126 : List Entry := [(1,P159,P173),(30,P84,P84),(46,P86,P105),(135,P106,P88),(138,P30,P30),(196,P146,P146)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e126 : domino (profile (byFace 8)) (profile (byFace 6)) = D126 := by
  rw [f8e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D127 : List Entry := [(0,P189,P178),(3,P133,P119),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54),(137,P49,P27),(195,P166,P151),(198,P108,P89)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e127 : domino (profile (byFace 8)) (profile (byFace 7)) = D127 := by
  rw [f8e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D128 : List Entry := [(0,P193,P193),(3,P133,P119),(13,P160,P174),(16,P30,P30),(32,P30,P30),(39,P27,P49),(45,P119,P133),(48,P54,P54),(58,P89,P108),(137,P49,P27),(144,P149,P149),(176,P145,P145),(195,P174,P160),(198,P108,P89),(208,P148,P148)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e128 : domino (profile (byFace 8)) (profile (byFace 8)) = D128 := by
  rw [f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D129 : List Entry := [(12,P74,P40),(38,P30,P30),(57,P21,P14),(136,P30,P30),(143,P79,P29),(207,P61,P28)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e129 : domino (profile (byFace 8)) (profile (byFace 9)) = D129 := by
  rw [f8e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D130 : List Entry := [(1,P100,P117),(11,P76,P60),(30,P35,P50),(46,P35,P50),(56,P22,P22),(135,P80,P48),(138,P21,P14),(196,P85,P85),(206,P63,P42)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e130 : domino (profile (byFace 8)) (profile (byFace 10)) = D130 := by
  rw [f8e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D131 : List Entry := [(0,P140,P131),(3,P71,P59),(10,P77,P70),(16,P85,P85),(23,P103,P82),(32,P12,P12),(45,P68,P68),(48,P22,P22),(55,P22,P22),(137,P20,P10),(195,P121,P95),(198,P51,P36),(205,P51,P36)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e131 : domino (profile (byFace 8)) (profile (byFace 11)) = D131 := by
  rw [f8e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D132 : List Entry := [(9,P47,P69),(15,P84,P84),(54,P14,P21),(204,P31,P31)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e132 : domino (profile (byFace 8)) (profile (byFace 12)) = D132 := by
  rw [f8e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D133 : List Entry := [(1,P159,P173),(8,P186,P156),(30,P84,P84),(46,P86,P105),(53,P108,P89),(135,P103,P82),(196,P146,P146),(203,P164,P144)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e133 : domino (profile (byFace 8)) (profile (byFace 13)) = D133 := by
  rw [f8e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D134 : List Entry := [(0,P189,P178),(3,P133,P119),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54),(137,P49,P27),(195,P166,P151),(198,P108,P89)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e134 : domino (profile (byFace 8)) (profile (byFace 14)) = D134 := by
  rw [f8e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D135 : List Entry := [(2,P30,P30),(15,P120,P94),(18,P50,P35),(25,P50,P35),(120,P102,P138),(123,P39,P62),(126,P88,P106),(130,P48,P80),(133,P82,P103),(181,P45,P75),(184,P18,P25),(187,P43,P64),(188,P47,P69),(191,P91,P110),(194,P43,P64)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e135 : domino (profile (byFace 9)) (profile (byFace 0)) = D135 := by
  rw [f9e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D136 : List Entry := [(122,P30,P30),(129,P30,P30),(180,P46,P58),(183,P14,P21),(186,P30,P30),(190,P12,P12),(193,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e136 : domino (profile (byFace 9)) (profile (byFace 1)) = D136 := by
  rw [f9e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D137 : List Entry := [(121,P27,P49),(124,P87,P107),(127,P27,P49),(128,P27,P49),(131,P10,P20),(134,P27,P49),(185,P27,P49)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e137 : domino (profile (byFace 9)) (profile (byFace 2)) = D137 := by
  rw [f9e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D138 : List Entry := [(120,P32,P33),(126,P30,P30),(130,P14,P21),(181,P14,P21),(184,P37,P53),(187,P14,P21),(188,P14,P21),(191,P5,P8),(194,P14,P21)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e138 : domino (profile (byFace 9)) (profile (byFace 3)) = D138 := by
  rw [f9e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D139 : List Entry := [(122,P88,P106),(180,P18,P25),(183,P43,P64)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e139 : domino (profile (byFace 9)) (profile (byFace 4)) = D139 := by
  rw [f9e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D140 : List Entry := [(182,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e140 : domino (profile (byFace 9)) (profile (byFace 5)) = D140 := by
  rw [f9e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D141 : List Entry := [(120,P87,P107),(123,P27,P49),(181,P27,P49)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e141 : domino (profile (byFace 9)) (profile (byFace 6)) = D141 := by
  rw [f9e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D142 : List Entry := [(122,P30,P30),(180,P37,P53),(183,P14,P21)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e142 : domino (profile (byFace 9)) (profile (byFace 7)) = D142 := by
  rw [f9e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D143 : List Entry := [(24,P30,P30),(122,P30,P30),(129,P29,P79),(180,P40,P74),(183,P14,P21),(193,P28,P61)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e143 : domino (profile (byFace 9)) (profile (byFace 8)) = D143 := by
  rw [f9e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D144 : List Entry := [(0,P145,P145),(16,P145,P145),(23,P163,P143),(121,P143,P163),(128,P149,P149),(192,P31,P31)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e144 : domino (profile (byFace 9)) (profile (byFace 9)) = D144 := by
  rw [f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D145 : List Entry := [(2,P84,P84),(15,P165,P150),(18,P105,P86),(120,P153,P168),(123,P89,P108),(181,P10,P20),(191,P36,P51)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e145 : domino (profile (byFace 9)) (profile (byFace 10)) = D145 := by
  rw [f9e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D146 : List Entry := [(122,P12,P12),(180,P17,P23),(183,P5,P8),(190,P5,P8)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e146 : domino (profile (byFace 9)) (profile (byFace 11)) = D146 := by
  rw [f9e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D147 : List Entry := [(189,P3,P7)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e147 : domino (profile (byFace 9)) (profile (byFace 12)) = D147 := by
  rw [f9e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D148 : List Entry := [(120,P84,P84),(181,P27,P49),(188,P31,P31)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e148 : domino (profile (byFace 9)) (profile (byFace 13)) = D148 := by
  rw [f9e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D149 : List Entry := [(122,P30,P30),(180,P37,P53),(183,P14,P21)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e149 : domino (profile (byFace 9)) (profile (byFace 14)) = D149 := by
  rw [f9e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D150 : List Entry := [(0,P141,P141),(3,P57,P66),(6,P112,P111),(10,P81,P81),(13,P86,P105),(16,P118,P101),(19,P65,P44),(22,P109,P90),(23,P134,P93),(26,P65,P44),(29,P109,P90),(32,P12,P12),(45,P68,P68),(48,P22,P22),(55,P22,P22),(166,P70,P77),(169,P26,P26),(172,P67,P67),(173,P77,P70),(176,P114,P114),(179,P67,P67)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e150 : domino (profile (byFace 10)) (profile (byFace 0)) = D150 := by
  rw [f10e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D151 : List Entry := [(2,P50,P35),(9,P50,P35),(15,P132,P92),(18,P50,P35),(21,P103,P82),(25,P49,P27),(28,P103,P82),(165,P71,P59),(168,P22,P22),(171,P50,P35),(175,P21,P14),(178,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e151 : domino (profile (byFace 10)) (profile (byFace 1)) = D151 := by
  rw [f10e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D152 : List Entry := [(1,P35,P50),(4,P111,P112),(7,P35,P50),(8,P35,P50),(11,P14,P21),(14,P35,P50),(20,P84,P84),(170,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e152 : domino (profile (byFace 10)) (profile (byFace 2)) = D152 := by
  rw [f10e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D153 : List Entry := [(0,P52,P38),(6,P50,P35),(10,P22,P22),(16,P50,P35),(19,P109,P90),(22,P50,P35),(23,P50,P35),(26,P21,P14),(29,P50,P35),(166,P22,P22),(169,P56,P56),(172,P22,P22),(173,P22,P22),(176,P9,P9),(179,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e153 : domino (profile (byFace 10)) (profile (byFace 3)) = D153 := by
  rw [f10e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D154 : List Entry := [(2,P112,P111),(15,P65,P44),(18,P109,P90),(165,P26,P26),(168,P67,P67)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e154 : domino (profile (byFace 10)) (profile (byFace 4)) = D154 := by
  rw [f10e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D155 : List Entry := [(17,P103,P82),(167,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e155 : domino (profile (byFace 10)) (profile (byFace 5)) = D155 := by
  rw [f10e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D156 : List Entry := [(0,P111,P112),(3,P35,P50),(16,P84,P84),(166,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e156 : domino (profile (byFace 10)) (profile (byFace 6)) = D156 := by
  rw [f10e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D157 : List Entry := [(2,P50,P35),(15,P109,P90),(18,P50,P35),(165,P56,P56),(168,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e157 : domino (profile (byFace 10)) (profile (byFace 7)) = D157 := by
  rw [f10e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D158 : List Entry := [(2,P50,P35),(9,P48,P80),(15,P117,P100),(18,P50,P35),(28,P85,P85),(54,P14,P21),(165,P60,P76),(168,P22,P22),(178,P42,P63)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e158 : domino (profile (byFace 10)) (profile (byFace 8)) = D158 := by
  rw [f10e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D159 : List Entry := [(1,P150,P165),(8,P168,P153),(27,P20,P10),(30,P84,P84),(46,P86,P105),(53,P108,P89),(177,P51,P36)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e159 : domino (profile (byFace 10)) (profile (byFace 9)) = D159 := by
  rw [f10e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D160 : List Entry := [(0,P171,P171),(3,P113,P113),(16,P41,P41),(26,P21,P14),(32,P30,P30),(45,P113,P113),(48,P54,P54),(166,P14,P21),(176,P55,P55)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e160 : domino (profile (byFace 10)) (profile (byFace 10)) = D160 := by
  rw [f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D161 : List Entry := [(2,P21,P14),(15,P65,P44),(18,P21,P14),(25,P21,P14),(165,P24,P24),(168,P9,P9),(175,P9,P9)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e161 : domino (profile (byFace 10)) (profile (byFace 11)) = D161 := by
  rw [f10e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D162 : List Entry := [(24,P12,P12),(174,P5,P8)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e162 : domino (profile (byFace 10)) (profile (byFace 12)) = D162 := by
  rw [f10e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D163 : List Entry := [(0,P105,P86),(16,P84,P84),(23,P104,P83),(166,P35,P50),(173,P51,P36)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e163 : domino (profile (byFace 10)) (profile (byFace 13)) = D163 := by
  rw [f10e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D164 : List Entry := [(2,P50,P35),(15,P109,P90),(18,P50,P35),(165,P56,P56),(168,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e164 : domino (profile (byFace 10)) (profile (byFace 14)) = D164 := by
  rw [f10e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D165 : List Entry := [(1,P125,P135),(4,P78,P78),(7,P123,P123),(8,P139,P128),(11,P72,P72),(14,P123,P123),(20,P31,P31),(30,P46,P58),(36,P31,P31),(40,P14,P21),(46,P59,P71),(49,P24,P24),(52,P56,P56),(53,P71,P59),(56,P24,P24),(59,P56,P56),(125,P27,P49),(151,P59,P71),(154,P26,P26),(157,P56,P56),(158,P76,P60),(161,P24,P24),(164,P56,P56)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e165 : domino (profile (byFace 11)) (profile (byFace 0)) = D165 := by
  rw [f11e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D166 : List Entry := [(0,P140,P131),(3,P68,P68),(6,P120,P94),(10,P65,P44),(13,P120,P94),(16,P85,P85),(32,P12,P12),(45,P71,P59),(48,P22,P22),(51,P50,P35),(55,P21,P14),(58,P50,P35),(121,P82,P103),(150,P77,P70),(153,P22,P22),(156,P50,P35),(160,P21,P14),(163,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e166 : domino (profile (byFace 11)) (profile (byFace 1)) = D166 := by
  rw [f11e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D167 : List Entry := [(5,P94,P120),(34,P30,P30),(50,P35,P50),(155,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e167 : domino (profile (byFace 11)) (profile (byFace 2)) = D167 := by
  rw [f11e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D168 : List Entry := [(1,P68,P68),(4,P130,P130),(7,P68,P68),(8,P68,P68),(11,P24,P24),(14,P68,P68),(20,P85,P85),(30,P12,P12),(36,P12,P12),(46,P22,P22),(49,P56,P56),(52,P22,P22),(53,P22,P22),(56,P9,P9),(59,P22,P22),(125,P82,P103),(151,P22,P22),(154,P67,P67),(157,P22,P22),(158,P22,P22),(161,P9,P9),(164,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e168 : domino (profile (byFace 11)) (profile (byFace 3)) = D168 := by
  rw [f11e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D169 : List Entry := [(0,P78,P78),(3,P123,P123),(16,P31,P31),(32,P31,P31),(45,P24,P24),(48,P56,P56),(121,P27,P49),(150,P26,P26),(153,P56,P56)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e169 : domino (profile (byFace 11)) (profile (byFace 4)) = D169 := by
  rw [f11e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D170 : List Entry := [(2,P120,P94),(47,P50,P35),(152,P50,P35)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e170 : domino (profile (byFace 11)) (profile (byFace 5)) = D170 := by
  rw [f11e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D171 : List Entry := [(1,P94,P120),(30,P30,P30),(46,P35,P50),(151,P35,P50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e171 : domino (profile (byFace 11)) (profile (byFace 6)) = D171 := by
  rw [f11e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D172 : List Entry := [(0,P130,P130),(3,P68,P68),(16,P85,P85),(32,P12,P12),(45,P56,P56),(48,P22,P22),(121,P82,P103),(150,P67,P67),(153,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e172 : domino (profile (byFace 11)) (profile (byFace 7)) = D172 := by
  rw [f11e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D173 : List Entry := [(0,P131,P140),(3,P68,P68),(13,P95,P121),(16,P85,P85),(32,P12,P12),(39,P10,P20),(45,P59,P71),(48,P22,P22),(58,P36,P51),(121,P82,P103),(150,P70,P77),(153,P22,P22),(163,P36,P51)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e173 : domino (profile (byFace 11)) (profile (byFace 8)) = D173 := by
  rw [f11e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D174 : List Entry := [(12,P23,P17),(38,P12,P12),(57,P8,P5),(162,P8,P5)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e174 : domino (profile (byFace 11)) (profile (byFace 9)) = D174 := by
  rw [f11e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D175 : List Entry := [(1,P44,P65),(11,P24,P24),(30,P14,P21),(46,P14,P21),(56,P9,P9),(151,P14,P21),(161,P9,P9)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e175 : domino (profile (byFace 11)) (profile (byFace 10)) = D175 := by
  rw [f11e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D176 : List Entry := [(0,P172,P172),(3,P24,P24),(10,P114,P114),(16,P147,P147),(23,P163,P143),(32,P4,P4),(45,P24,P24),(48,P9,P9),(55,P9,P9),(121,P143,P163),(128,P145,P145),(150,P114,P114),(153,P9,P9),(160,P55,P55)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e176 : domino (profile (byFace 11)) (profile (byFace 11)) = D176 := by
  rw [f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D177 : List Entry := [(9,P91,P110),(15,P146,P146),(54,P5,P8),(120,P142,P162),(159,P36,P51)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e177 : domino (profile (byFace 11)) (profile (byFace 12)) = D177 := by
  rw [f11e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D178 : List Entry := [(1,P94,P120),(8,P129,P97),(30,P30,P30),(46,P35,P50),(53,P51,P36),(151,P35,P50),(158,P63,P42)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e178 : domino (profile (byFace 11)) (profile (byFace 13)) = D178 := by
  rw [f11e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D179 : List Entry := [(0,P130,P130),(3,P68,P68),(16,P85,P85),(32,P12,P12),(45,P56,P56),(48,P22,P22),(121,P82,P103),(150,P67,P67),(153,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e179 : domino (profile (byFace 11)) (profile (byFace 14)) = D179 := by
  rw [f11e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D180 : List Entry := [(5,P30,P30),(136,P58,P46),(139,P25,P18),(142,P53,P37),(143,P74,P40),(146,P23,P17),(149,P53,P37)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e180 : domino (profile (byFace 12)) (profile (byFace 0)) = D180 := by
  rw [f12e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D181 : List Entry := [(1,P84,P84),(135,P75,P45),(138,P21,P14),(141,P49,P27),(145,P20,P10),(148,P49,P27)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e181 : domino (profile (byFace 12)) (profile (byFace 1)) = D181 := by
  rw [f12e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D182 : List Entry := [(140,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e182 : domino (profile (byFace 12)) (profile (byFace 2)) = D182 := by
  rw [f12e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D183 : List Entry := [(5,P84,P84),(136,P21,P14),(139,P64,P43),(142,P21,P14),(143,P21,P14),(146,P8,P5),(149,P21,P14)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e183 : domino (profile (byFace 12)) (profile (byFace 3)) = D183 := by
  rw [f12e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D184 : List Entry := [(1,P30,P30),(135,P25,P18),(138,P53,P37)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e184 : domino (profile (byFace 12)) (profile (byFace 4)) = D184 := by
  rw [f12e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D185 : List Entry := [(137,P49,P27)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e185 : domino (profile (byFace 12)) (profile (byFace 5)) = D185 := by
  rw [f12e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D186 : List Entry := [(136,P30,P30)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e186 : domino (profile (byFace 12)) (profile (byFace 6)) = D186 := by
  rw [f12e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D187 : List Entry := [(1,P84,P84),(135,P64,P43),(138,P21,P14)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e187 : domino (profile (byFace 12)) (profile (byFace 7)) = D187 := by
  rw [f12e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D188 : List Entry := [(1,P84,P84),(135,P69,P47),(138,P21,P14),(148,P31,P31)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e188 : domino (profile (byFace 12)) (profile (byFace 8)) = D188 := by
  rw [f12e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D189 : List Entry := [(147,P7,P3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e189 : domino (profile (byFace 12)) (profile (byFace 9)) = D189 := by
  rw [f12e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D190 : List Entry := [(136,P12,P12),(146,P8,P5)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e190 : domino (profile (byFace 12)) (profile (byFace 10)) = D190 := by
  rw [f12e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D191 : List Entry := [(1,P146,P146),(8,P162,P142),(135,P110,P91),(138,P8,P5),(145,P51,P36)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e191 : domino (profile (byFace 12)) (profile (byFace 11)) = D191 := by
  rw [f12e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D192 : List Entry := [(0,P145,P145),(144,P31,P31)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e192 : domino (profile (byFace 12)) (profile (byFace 12)) = D192 := by
  rw [f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D193 : List Entry := [(136,P30,P30),(143,P61,P28)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e193 : domino (profile (byFace 12)) (profile (byFace 13)) = D193 := by
  rw [f12e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D194 : List Entry := [(1,P84,P84),(135,P64,P43),(138,P21,P14)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e194 : domino (profile (byFace 12)) (profile (byFace 14)) = D194 := by
  rw [f12e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D195 : List Entry := [(0,P159,P173),(6,P146,P146),(10,P86,P105),(16,P173,P159),(19,P120,P94),(22,P165,P150),(23,P184,P154),(26,P120,P94),(29,P165,P150),(121,P155,P185),(124,P96,P122),(127,P151,P166),(128,P160,P174),(131,P95,P121),(134,P151,P166)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e195 : domino (profile (byFace 13)) (profile (byFace 0)) = D195 := by
  rw [f13e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D196 : List Entry := [(2,P84,P84),(15,P184,P154),(18,P105,P86),(21,P162,P142),(25,P103,P82),(28,P162,P142),(120,P161,P175),(123,P89,P108),(126,P146,P146),(130,P85,P85),(133,P146,P146)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e196 : domino (profile (byFace 13)) (profile (byFace 1)) = D196 := by
  rw [f13e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D197 : List Entry := [(4,P145,P145),(20,P145,P145),(125,P143,P163)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e197 : domino (profile (byFace 13)) (profile (byFace 2)) = D197 := by
  rw [f13e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D198 : List Entry := [(0,P84,P84),(6,P84,P84),(16,P105,P86),(19,P165,P150),(22,P105,P86),(23,P105,P86),(26,P50,P35),(29,P105,P86),(121,P89,P108),(124,P152,P167),(127,P89,P108),(128,P89,P108),(131,P36,P51),(134,P89,P108)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e198 : domino (profile (byFace 13)) (profile (byFace 3)) = D198 := by
  rw [f13e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D199 : List Entry := [(2,P146,P146),(15,P120,P94),(18,P165,P150),(120,P96,P122),(123,P151,P166)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e199 : domino (profile (byFace 13)) (profile (byFace 4)) = D199 := by
  rw [f13e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D200 : List Entry := [(17,P162,P142),(122,P146,P146)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e200 : domino (profile (byFace 13)) (profile (byFace 5)) = D200 := by
  rw [f13e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D201 : List Entry := [(0,P145,P145),(16,P145,P145),(121,P143,P163)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e201 : domino (profile (byFace 13)) (profile (byFace 6)) = D201 := by
  rw [f13e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D202 : List Entry := [(2,P84,P84),(15,P165,P150),(18,P105,P86),(120,P152,P167),(123,P89,P108)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e202 : domino (profile (byFace 13)) (profile (byFace 7)) = D202 := by
  rw [f13e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D203 : List Entry := [(2,P84,P84),(9,P82,P103),(15,P173,P159),(18,P105,P86),(28,P146,P146),(120,P156,P186),(123,P89,P108),(133,P144,P164)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e203 : domino (profile (byFace 13)) (profile (byFace 8)) = D203 := by
  rw [f13e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D204 : List Entry := [(8,P84,P84),(27,P49,P27),(132,P31,P31)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e204 : domino (profile (byFace 13)) (profile (byFace 9)) = D204 := by
  rw [f13e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D205 : List Entry := [(0,P86,P105),(16,P84,P84),(26,P50,P35),(121,P83,P104),(131,P36,P51)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e205 : domino (profile (byFace 13)) (profile (byFace 10)) = D205 := by
  rw [f13e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D206 : List Entry := [(2,P30,P30),(15,P120,P94),(18,P50,P35),(25,P50,P35),(120,P97,P129),(123,P36,P51),(130,P42,P63)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e206 : domino (profile (byFace 13)) (profile (byFace 11)) = D206 := by
  rw [f13e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D207 : List Entry := [(24,P30,P30),(129,P28,P61)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e207 : domino (profile (byFace 13)) (profile (byFace 12)) = D207 := by
  rw [f13e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D208 : List Entry := [(0,P145,P145),(16,P145,P145),(23,P163,P143),(121,P143,P163),(128,P148,P148)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e208 : domino (profile (byFace 13)) (profile (byFace 13)) = D208 := by
  rw [f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D209 : List Entry := [(2,P84,P84),(15,P165,P150),(18,P105,P86),(120,P152,P167),(123,P89,P108)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e209 : domino (profile (byFace 13)) (profile (byFace 14)) = D209 := by
  rw [f13e, f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D210 : List Entry := [(1,P176,P187),(4,P124,P124),(7,P169,P169),(8,P188,P177),(11,P123,P123),(14,P169,P169),(20,P12,P12),(30,P98,P115),(36,P85,P85),(40,P35,P50),(46,P119,P133),(49,P68,P68),(52,P113,P113),(53,P133,P119),(56,P68,P68),(59,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e210 : domino (profile (byFace 14)) (profile (byFace 0)) = D210 := by
  rw [f14e, f0e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D211 : List Entry := [(0,P189,P178),(3,P113,P113),(6,P165,P150),(10,P109,P90),(13,P165,P150),(16,P30,P30),(32,P30,P30),(45,P133,P119),(48,P54,P54),(51,P105,P86),(55,P50,P35),(58,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e211 : domino (profile (byFace 14)) (profile (byFace 1)) = D211 := by
  rw [f14e, f1e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D212 : List Entry := [(5,P150,P165),(34,P84,P84),(50,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e212 : domino (profile (byFace 14)) (profile (byFace 2)) = D212 := by
  rw [f14e, f2e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D213 : List Entry := [(1,P113,P113),(4,P170,P170),(7,P113,P113),(8,P113,P113),(11,P56,P56),(14,P113,P113),(20,P30,P30),(30,P30,P30),(36,P30,P30),(46,P54,P54),(49,P113,P113),(52,P54,P54),(53,P54,P54),(56,P22,P22),(59,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e213 : domino (profile (byFace 14)) (profile (byFace 3)) = D213 := by
  rw [f14e, f3e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D214 : List Entry := [(0,P124,P124),(3,P169,P169),(16,P12,P12),(32,P85,P85),(45,P68,P68),(48,P113,P113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e214 : domino (profile (byFace 14)) (profile (byFace 4)) = D214 := by
  rw [f14e, f4e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D215 : List Entry := [(2,P165,P150),(47,P105,P86)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e215 : domino (profile (byFace 14)) (profile (byFace 5)) = D215 := by
  rw [f14e, f5e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D216 : List Entry := [(1,P150,P165),(30,P84,P84),(46,P86,P105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e216 : domino (profile (byFace 14)) (profile (byFace 6)) = D216 := by
  rw [f14e, f6e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D217 : List Entry := [(0,P170,P170),(3,P113,P113),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e217 : domino (profile (byFace 14)) (profile (byFace 7)) = D217 := by
  rw [f14e, f7e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D218 : List Entry := [(0,P178,P189),(3,P113,P113),(13,P151,P166),(16,P30,P30),(32,P30,P30),(39,P27,P49),(45,P119,P133),(48,P54,P54),(58,P89,P108)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e218 : domino (profile (byFace 14)) (profile (byFace 8)) = D218 := by
  rw [f14e, f8e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D219 : List Entry := [(12,P53,P37),(38,P30,P30),(57,P21,P14)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e219 : domino (profile (byFace 14)) (profile (byFace 9)) = D219 := by
  rw [f14e, f9e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D220 : List Entry := [(1,P90,P109),(11,P56,P56),(30,P35,P50),(46,P35,P50),(56,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e220 : domino (profile (byFace 14)) (profile (byFace 10)) = D220 := by
  rw [f14e, f10e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D221 : List Entry := [(0,P130,P130),(3,P56,P56),(10,P67,P67),(16,P85,P85),(23,P103,P82),(32,P12,P12),(45,P68,P68),(48,P22,P22),(55,P22,P22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e221 : domino (profile (byFace 14)) (profile (byFace 11)) = D221 := by
  rw [f14e, f11e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D222 : List Entry := [(9,P43,P64),(15,P84,P84),(54,P14,P21)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e222 : domino (profile (byFace 14)) (profile (byFace 12)) = D222 := by
  rw [f14e, f12e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D223 : List Entry := [(1,P150,P165),(8,P167,P152),(30,P84,P84),(46,P86,P105),(53,P108,P89)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e223 : domino (profile (byFace 14)) (profile (byFace 13)) = D223 := by
  rw [f14e, f13e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def D224 : List Entry := [(0,P170,P170),(3,P113,P113),(16,P30,P30),(32,P30,P30),(45,P113,P113),(48,P54,P54)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem e224 : domino (profile (byFace 14)) (profile (byFace 14)) = D224 := by
  rw [f14e]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V225 : List (List Entry) := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V224 : List (List Entry) := D224 :: V225

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V223 : List (List Entry) := D223 :: V224

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V222 : List (List Entry) := D222 :: V223

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V221 : List (List Entry) := D221 :: V222

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V220 : List (List Entry) := D220 :: V221

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V219 : List (List Entry) := D219 :: V220

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V218 : List (List Entry) := D218 :: V219

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V217 : List (List Entry) := D217 :: V218

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V216 : List (List Entry) := D216 :: V217

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V215 : List (List Entry) := D215 :: V216

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V214 : List (List Entry) := D214 :: V215

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V213 : List (List Entry) := D213 :: V214

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V212 : List (List Entry) := D212 :: V213

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V211 : List (List Entry) := D211 :: V212

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V210 : List (List Entry) := D210 :: V211

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V209 : List (List Entry) := D209 :: V210

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V208 : List (List Entry) := D208 :: V209

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V207 : List (List Entry) := D207 :: V208

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V206 : List (List Entry) := D206 :: V207

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V205 : List (List Entry) := D205 :: V206

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V204 : List (List Entry) := D204 :: V205

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V203 : List (List Entry) := D203 :: V204

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V202 : List (List Entry) := D202 :: V203

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V201 : List (List Entry) := D201 :: V202

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V200 : List (List Entry) := D200 :: V201

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V199 : List (List Entry) := D199 :: V200

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V198 : List (List Entry) := D198 :: V199

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V197 : List (List Entry) := D197 :: V198

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V196 : List (List Entry) := D196 :: V197

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V195 : List (List Entry) := D195 :: V196

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V194 : List (List Entry) := D194 :: V195

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V193 : List (List Entry) := D193 :: V194

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V192 : List (List Entry) := D192 :: V193

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V191 : List (List Entry) := D191 :: V192

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V190 : List (List Entry) := D190 :: V191

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V189 : List (List Entry) := D189 :: V190

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V188 : List (List Entry) := D188 :: V189

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V187 : List (List Entry) := D187 :: V188

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V186 : List (List Entry) := D186 :: V187

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V185 : List (List Entry) := D185 :: V186

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V184 : List (List Entry) := D184 :: V185

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V183 : List (List Entry) := D183 :: V184

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V182 : List (List Entry) := D182 :: V183

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V181 : List (List Entry) := D181 :: V182

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V180 : List (List Entry) := D180 :: V181

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V179 : List (List Entry) := D179 :: V180

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V178 : List (List Entry) := D178 :: V179

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V177 : List (List Entry) := D177 :: V178

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V176 : List (List Entry) := D176 :: V177

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V175 : List (List Entry) := D175 :: V176

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V174 : List (List Entry) := D174 :: V175

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V173 : List (List Entry) := D173 :: V174

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V172 : List (List Entry) := D172 :: V173

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V171 : List (List Entry) := D171 :: V172

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V170 : List (List Entry) := D170 :: V171

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V169 : List (List Entry) := D169 :: V170

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V168 : List (List Entry) := D168 :: V169

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V167 : List (List Entry) := D167 :: V168

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V166 : List (List Entry) := D166 :: V167

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V165 : List (List Entry) := D165 :: V166

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V164 : List (List Entry) := D164 :: V165

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V163 : List (List Entry) := D163 :: V164

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V162 : List (List Entry) := D162 :: V163

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V161 : List (List Entry) := D161 :: V162

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V160 : List (List Entry) := D160 :: V161

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V159 : List (List Entry) := D159 :: V160

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V158 : List (List Entry) := D158 :: V159

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V157 : List (List Entry) := D157 :: V158

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V156 : List (List Entry) := D156 :: V157

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V155 : List (List Entry) := D155 :: V156

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V154 : List (List Entry) := D154 :: V155

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V153 : List (List Entry) := D153 :: V154

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V152 : List (List Entry) := D152 :: V153

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V151 : List (List Entry) := D151 :: V152

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V150 : List (List Entry) := D150 :: V151

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V149 : List (List Entry) := D149 :: V150

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V148 : List (List Entry) := D148 :: V149

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V147 : List (List Entry) := D147 :: V148

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V146 : List (List Entry) := D146 :: V147

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V145 : List (List Entry) := D145 :: V146

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V144 : List (List Entry) := D144 :: V145

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V143 : List (List Entry) := D143 :: V144

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V142 : List (List Entry) := D142 :: V143

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V141 : List (List Entry) := D141 :: V142

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V140 : List (List Entry) := D140 :: V141

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V139 : List (List Entry) := D139 :: V140

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V138 : List (List Entry) := D138 :: V139

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V137 : List (List Entry) := D137 :: V138

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V136 : List (List Entry) := D136 :: V137

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V135 : List (List Entry) := D135 :: V136

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V134 : List (List Entry) := D134 :: V135

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V133 : List (List Entry) := D133 :: V134

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V132 : List (List Entry) := D132 :: V133

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V131 : List (List Entry) := D131 :: V132

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V130 : List (List Entry) := D130 :: V131

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V129 : List (List Entry) := D129 :: V130

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V128 : List (List Entry) := D128 :: V129

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V127 : List (List Entry) := D127 :: V128

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V126 : List (List Entry) := D126 :: V127

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V125 : List (List Entry) := D125 :: V126

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V124 : List (List Entry) := D124 :: V125

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V123 : List (List Entry) := D123 :: V124

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V122 : List (List Entry) := D122 :: V123

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V121 : List (List Entry) := D121 :: V122

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V120 : List (List Entry) := D120 :: V121

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V119 : List (List Entry) := D119 :: V120

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V118 : List (List Entry) := D118 :: V119

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V117 : List (List Entry) := D117 :: V118

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V116 : List (List Entry) := D116 :: V117

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V115 : List (List Entry) := D115 :: V116

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V114 : List (List Entry) := D114 :: V115

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V113 : List (List Entry) := D113 :: V114

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V112 : List (List Entry) := D112 :: V113

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V111 : List (List Entry) := D111 :: V112

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V110 : List (List Entry) := D110 :: V111

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V109 : List (List Entry) := D109 :: V110

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V108 : List (List Entry) := D108 :: V109

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V107 : List (List Entry) := D107 :: V108

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V106 : List (List Entry) := D106 :: V107

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V105 : List (List Entry) := D105 :: V106

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V104 : List (List Entry) := D104 :: V105

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V103 : List (List Entry) := D103 :: V104

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V102 : List (List Entry) := D102 :: V103

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V101 : List (List Entry) := D101 :: V102

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V100 : List (List Entry) := D100 :: V101

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V99 : List (List Entry) := D99 :: V100

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V98 : List (List Entry) := D98 :: V99

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V97 : List (List Entry) := D97 :: V98

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V96 : List (List Entry) := D96 :: V97

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V95 : List (List Entry) := D95 :: V96

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V94 : List (List Entry) := D94 :: V95

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V93 : List (List Entry) := D93 :: V94

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V92 : List (List Entry) := D92 :: V93

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V91 : List (List Entry) := D91 :: V92

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V90 : List (List Entry) := D90 :: V91

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V89 : List (List Entry) := D89 :: V90

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V88 : List (List Entry) := D88 :: V89

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V87 : List (List Entry) := D87 :: V88

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V86 : List (List Entry) := D86 :: V87

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V85 : List (List Entry) := D85 :: V86

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V84 : List (List Entry) := D84 :: V85

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V83 : List (List Entry) := D83 :: V84

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V82 : List (List Entry) := D82 :: V83

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V81 : List (List Entry) := D81 :: V82

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V80 : List (List Entry) := D80 :: V81

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V79 : List (List Entry) := D79 :: V80

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V78 : List (List Entry) := D78 :: V79

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V77 : List (List Entry) := D77 :: V78

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V76 : List (List Entry) := D76 :: V77

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V75 : List (List Entry) := D75 :: V76

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V74 : List (List Entry) := D74 :: V75

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V73 : List (List Entry) := D73 :: V74

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V72 : List (List Entry) := D72 :: V73

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V71 : List (List Entry) := D71 :: V72

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V70 : List (List Entry) := D70 :: V71

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V69 : List (List Entry) := D69 :: V70

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V68 : List (List Entry) := D68 :: V69

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V67 : List (List Entry) := D67 :: V68

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V66 : List (List Entry) := D66 :: V67

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V65 : List (List Entry) := D65 :: V66

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V64 : List (List Entry) := D64 :: V65

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V63 : List (List Entry) := D63 :: V64

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V62 : List (List Entry) := D62 :: V63

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V61 : List (List Entry) := D61 :: V62

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V60 : List (List Entry) := D60 :: V61

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V59 : List (List Entry) := D59 :: V60

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V58 : List (List Entry) := D58 :: V59

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V57 : List (List Entry) := D57 :: V58

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V56 : List (List Entry) := D56 :: V57

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V55 : List (List Entry) := D55 :: V56

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V54 : List (List Entry) := D54 :: V55

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V53 : List (List Entry) := D53 :: V54

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V52 : List (List Entry) := D52 :: V53

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V51 : List (List Entry) := D51 :: V52

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V50 : List (List Entry) := D50 :: V51

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V49 : List (List Entry) := D49 :: V50

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V48 : List (List Entry) := D48 :: V49

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V47 : List (List Entry) := D47 :: V48

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V46 : List (List Entry) := D46 :: V47

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V45 : List (List Entry) := D45 :: V46

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V44 : List (List Entry) := D44 :: V45

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V43 : List (List Entry) := D43 :: V44

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V42 : List (List Entry) := D42 :: V43

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V41 : List (List Entry) := D41 :: V42

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V40 : List (List Entry) := D40 :: V41

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V39 : List (List Entry) := D39 :: V40

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V38 : List (List Entry) := D38 :: V39

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V37 : List (List Entry) := D37 :: V38

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V36 : List (List Entry) := D36 :: V37

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V35 : List (List Entry) := D35 :: V36

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V34 : List (List Entry) := D34 :: V35

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V33 : List (List Entry) := D33 :: V34

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V32 : List (List Entry) := D32 :: V33

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V31 : List (List Entry) := D31 :: V32

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V30 : List (List Entry) := D30 :: V31

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V29 : List (List Entry) := D29 :: V30

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V28 : List (List Entry) := D28 :: V29

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V27 : List (List Entry) := D27 :: V28

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V26 : List (List Entry) := D26 :: V27

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V25 : List (List Entry) := D25 :: V26

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V24 : List (List Entry) := D24 :: V25

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V23 : List (List Entry) := D23 :: V24

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V22 : List (List Entry) := D22 :: V23

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V21 : List (List Entry) := D21 :: V22

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V20 : List (List Entry) := D20 :: V21

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V19 : List (List Entry) := D19 :: V20

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V18 : List (List Entry) := D18 :: V19

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V17 : List (List Entry) := D17 :: V18

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V16 : List (List Entry) := D16 :: V17

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V15 : List (List Entry) := D15 :: V16

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V14 : List (List Entry) := D14 :: V15

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V13 : List (List Entry) := D13 :: V14

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V12 : List (List Entry) := D12 :: V13

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V11 : List (List Entry) := D11 :: V12

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V10 : List (List Entry) := D10 :: V11

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V9 : List (List Entry) := D9 :: V10

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V8 : List (List Entry) := D8 :: V9

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V7 : List (List Entry) := D7 :: V8

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V6 : List (List Entry) := D6 :: V7

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V5 : List (List Entry) := D5 :: V6

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V4 : List (List Entry) := D4 :: V5

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V3 : List (List Entry) := D3 :: V4

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V2 : List (List Entry) := D2 :: V3

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V1 : List (List Entry) := D1 :: V2

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def V0 : List (List Entry) := D0 :: V1

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b0 : block D0 V1 = 19237390554 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b1 : block D1 V2 = 729287054 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b2 : block D2 V3 = 9589540 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b3 : block D3 V4 = 99916530 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b4 : block D4 V5 = 1460264283 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b5 : block D5 V6 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b6 : block D6 V7 = 6174679 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b7 : block D7 V8 = 197594848 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b8 : block D8 V9 = 381387300 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b9 : block D9 V10 = 10573926 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b10 : block D10 V11 = 523784694 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b11 : block D11 V12 = 456894837 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b12 : block D12 V13 = 31614 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b13 : block D13 V14 = 437120 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b14 : block D14 V15 = 38352544 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b15 : block D15 V16 = 728050286 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b16 : block D16 V17 = 106127340 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b17 : block D17 V18 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b18 : block D18 V19 = 51113102 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b19 : block D19 V20 = 332090000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b20 : block D20 V21 = 16996 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b21 : block D21 V22 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b22 : block D22 V23 = 49934056 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b23 : block D23 V24 = 94528250 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b24 : block D24 V25 = 7055 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b25 : block D25 V26 = 3294910 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b26 : block D26 V27 = 315444098 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b27 : block D27 V28 = 9807 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b28 : block D28 V29 = 347641 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b29 : block D29 V30 = 48103224 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b30 : block D30 V31 = 481052 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b31 : block D31 V32 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b32 : block D32 V33 = 123647 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b33 : block D33 V34 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b34 : block D34 V35 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b35 : block D35 V36 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b36 : block D36 V37 = 22068 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b37 : block D37 V38 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b38 : block D38 V39 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b39 : block D39 V40 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b40 : block D40 V41 = 7200 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b41 : block D41 V42 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b42 : block D42 V43 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b43 : block D43 V44 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b44 : block D44 V45 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b45 : block D45 V46 = 53968286 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b46 : block D46 V47 = 3561922 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b47 : block D47 V48 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b48 : block D48 V49 = 1113584 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b49 : block D49 V50 = 12624616 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b50 : block D50 V51 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b51 : block D51 V52 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b52 : block D52 V53 = 1090960 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b53 : block D53 V54 = 1800022 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b54 : block D54 V55 = 28976 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b55 : block D55 V56 = 935280 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b56 : block D56 V57 = 4434416 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b57 : block D57 V58 = 162 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b58 : block D58 V59 = 414 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b59 : block D59 V60 = 90160 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b60 : block D60 V61 = 1431446855 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b61 : block D61 V62 = 299547796 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b62 : block D62 V63 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b63 : block D63 V64 = 92522188 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b64 : block D64 V65 = 596755160 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b65 : block D65 V66 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b66 : block D66 V67 = 20412 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b67 : block D67 V68 = 119942422 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b68 : block D68 V69 = 248970354 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b69 : block D69 V70 = 16632 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b70 : block D70 V71 = 5641166 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b71 : block D71 V72 = 450009424 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b72 : block D72 V73 = 28116 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b73 : block D73 V74 = 1249908 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b74 : block D74 V75 = 95543854 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b75 : block D75 V76 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b76 : block D76 V77 = 149284 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b77 : block D77 V78 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b78 : block D78 V79 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b79 : block D79 V80 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b80 : block D80 V81 = 54729 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b81 : block D81 V82 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b82 : block D82 V83 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b83 : block D83 V84 = 972 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b84 : block D84 V85 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b85 : block D85 V86 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b86 : block D86 V87 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b87 : block D87 V88 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b88 : block D88 V89 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b89 : block D89 V90 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b90 : block D90 V91 = 3206623 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b91 : block D91 V92 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b92 : block D92 V93 = 226316 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b93 : block D93 V94 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b94 : block D94 V95 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b95 : block D95 V96 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b96 : block D96 V97 = 131093 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b97 : block D97 V98 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b98 : block D98 V99 = 36 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b99 : block D99 V100 = 720 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b100 : block D100 V101 = 69552 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b101 : block D101 V102 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b102 : block D102 V103 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b103 : block D103 V104 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b104 : block D104 V105 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b105 : block D105 V106 = 184076256 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b106 : block D106 V107 = 28875016 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b107 : block D107 V108 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b108 : block D108 V109 = 13780628 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b109 : block D109 V110 = 92414102 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b110 : block D110 V111 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b111 : block D111 V112 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b112 : block D112 V113 = 14806520 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b113 : block D113 V114 = 27629760 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b114 : block D114 V115 = 1744 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b115 : block D115 V116 = 804040 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b116 : block D116 V117 = 91802758 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b117 : block D117 V118 = 3184 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b118 : block D118 V119 = 104336 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b119 : block D119 V120 = 14203640 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b120 : block D120 V121 = 351965618 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b121 : block D121 V122 = 51002260 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b122 : block D122 V123 = 144 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b123 : block D123 V124 = 22238882 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b124 : block D124 V125 = 176091306 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b125 : block D125 V126 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b126 : block D126 V127 = 72 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b127 : block D127 V128 = 24974260 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b128 : block D128 V129 = 47397636 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b129 : block D129 V130 = 3596 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b130 : block D130 V131 = 1488362 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b131 : block D131 V132 = 153124292 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b132 : block D132 V133 = 5204 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b133 : block D133 V134 = 165336 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b134 : block D134 V135 = 23004612 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b135 : block D135 V136 = 1234710 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b136 : block D136 V137 = 7055 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b137 : block D137 V138 = 144 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b138 : block D138 V139 = 1880 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b139 : block D139 V140 = 16632 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b140 : block D140 V141 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b141 : block D141 V142 = 72 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b142 : block D142 V143 = 1744 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b143 : block D143 V144 = 3492 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b144 : block D144 V145 = 137 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b145 : block D145 V146 = 20976 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b146 : block D146 V147 = 2796 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b147 : block D147 V148 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b148 : block D148 V149 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b149 : block D149 V150 = 96 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b150 : block D150 V151 = 203605790 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b151 : block D151 V152 = 90230 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b152 : block D152 V153 = 108360 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b153 : block D153 V154 = 389440 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b154 : block D154 V155 = 241014 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b155 : block D155 V156 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b156 : block D156 V157 = 61056 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b157 : block D157 V158 = 23200 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b158 : block D158 V159 = 52990 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b159 : block D159 V160 = 219624 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b160 : block D160 V161 = 18805640 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b161 : block D161 V162 = 46006 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b162 : block D162 V163 = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b163 : block D163 V164 = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b164 : block D164 V165 = 1120 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b165 : block D165 V166 = 355329689 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b166 : block D166 V167 = 121624514 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b167 : block D167 V168 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b168 : block D168 V169 = 13323948 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b169 : block D169 V170 = 175348056 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b170 : block D170 V171 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b171 : block D171 V172 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b172 : block D172 V173 = 38304250 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b173 : block D173 V174 = 68112868 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b174 : block D174 V175 = 2796 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b175 : block D175 V176 = 540118 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b176 : block D176 V177 = 99265748 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b177 : block D177 V178 = 8808 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b178 : block D178 V179 = 115800 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b179 : block D179 V180 = 11335750 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b180 : block D180 V181 = 31366 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b181 : block D181 V182 = 9047 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b182 : block D182 V183 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b183 : block D183 V184 = 162 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b184 : block D184 V185 = 21816 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b185 : block D185 V186 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b186 : block D186 V187 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b187 : block D187 V188 = 2752 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b188 : block D188 V189 = 4520 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b189 : block D189 V190 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b190 : block D190 V191 = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b191 : block D191 V192 = 8808 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b192 : block D192 V193 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b193 : block D193 V194 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b194 : block D194 V195 = 96 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b195 : block D195 V196 = 93718 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b196 : block D196 V197 = 14519 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b197 : block D197 V198 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b198 : block D198 V199 = 162 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b199 : block D199 V200 = 66456 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b200 : block D200 V201 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b201 : block D201 V202 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b202 : block D202 V203 = 4480 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b203 : block D203 V204 = 7256 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b204 : block D204 V205 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b205 : block D205 V206 = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b206 : block D206 V207 = 24360 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b207 : block D207 V208 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b208 : block D208 V209 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b209 : block D209 V210 = 96 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b210 : block D210 V211 = 11199128 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b211 : block D211 V212 = 2075168 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b212 : block D212 V213 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b213 : block D213 V214 = 30240 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b214 : block D214 V215 = 6909042 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b215 : block D215 V216 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b216 : block D216 V217 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b217 : block D217 V218 = 620800 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b218 : block D218 V219 = 1015264 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b219 : block D219 V220 = 96 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b220 : block D220 V221 = 1120 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b221 : block D221 V222 = 2326054 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b222 : block D222 V223 = 96 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b223 : block D223 V224 = 96 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem b224 : block D224 V225 = 17920 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem r15 : List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem dominos_eq : dominos = V0 := by
  simp only [dominos, r15, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73, e74, e75, e76, e77, e78, e79, e80, e81, e82, e83, e84, e85, e86, e87, e88, e89, e90, e91, e92, e93, e94, e95, e96, e97, e98, e99, e100, e101, e102, e103, e104, e105, e106, e107, e108, e109, e110, e111, e112, e113, e114, e115, e116, e117, e118, e119, e120, e121, e122, e123, e124, e125, e126, e127, e128, e129, e130, e131, e132, e133, e134, e135, e136, e137, e138, e139, e140, e141, e142, e143, e144, e145, e146, e147, e148, e149, e150, e151, e152, e153, e154, e155, e156, e157, e158, e159, e160, e161, e162, e163, e164, e165, e166, e167, e168, e169, e170, e171, e172, e173, e174, e175, e176, e177, e178, e179, e180, e181, e182, e183, e184, e185, e186, e187, e188, e189, e190, e191, e192, e193, e194, e195, e196, e197, e198, e199, e200, e201, e202, e203, e204, e205, e206, e207, e208, e209, e210, e211, e212, e213, e214, e215, e216, e217, e218, e219, e220, e221, e222, e223, e224]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem total_step (d : List Entry) (ds : List (List Entry)) (x y : Nat)
    (hb : block d ds = x) (hs : total ds = y) : total (d::ds) = x+y :=
  congrArg₂ Nat.add hb hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u225 : total V225 = 0 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u224 : total V224 = 17920 :=
  total_step D224 V225 17920 0 b224 u225

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u223 : total V223 = 18016 :=
  total_step D223 V224 96 17920 b223 u224

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u222 : total V222 = 18112 :=
  total_step D222 V223 96 18016 b222 u223

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u221 : total V221 = 2344166 :=
  total_step D221 V222 2326054 18112 b221 u222

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u220 : total V220 = 2345286 :=
  total_step D220 V221 1120 2344166 b220 u221

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u219 : total V219 = 2345382 :=
  total_step D219 V220 96 2345286 b219 u220

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u218 : total V218 = 3360646 :=
  total_step D218 V219 1015264 2345382 b218 u219

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u217 : total V217 = 3981446 :=
  total_step D217 V218 620800 3360646 b217 u218

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u216 : total V216 = 3981446 :=
  total_step D216 V217 0 3981446 b216 u217

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u215 : total V215 = 3981446 :=
  total_step D215 V216 0 3981446 b215 u216

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u214 : total V214 = 10890488 :=
  total_step D214 V215 6909042 3981446 b214 u215

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u213 : total V213 = 10920728 :=
  total_step D213 V214 30240 10890488 b213 u214

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u212 : total V212 = 10920728 :=
  total_step D212 V213 0 10920728 b212 u213

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u211 : total V211 = 12995896 :=
  total_step D211 V212 2075168 10920728 b211 u212

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u210 : total V210 = 24195024 :=
  total_step D210 V211 11199128 12995896 b210 u211

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u209 : total V209 = 24195120 :=
  total_step D209 V210 96 24195024 b209 u210

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u208 : total V208 = 24195121 :=
  total_step D208 V209 1 24195120 b208 u209

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u207 : total V207 = 24195122 :=
  total_step D207 V208 1 24195121 b207 u208

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u206 : total V206 = 24219482 :=
  total_step D206 V207 24360 24195122 b206 u207

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u205 : total V205 = 24219488 :=
  total_step D205 V206 6 24219482 b205 u206

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u204 : total V204 = 24219489 :=
  total_step D204 V205 1 24219488 b204 u205

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u203 : total V203 = 24226745 :=
  total_step D203 V204 7256 24219489 b203 u204

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u202 : total V202 = 24231225 :=
  total_step D202 V203 4480 24226745 b202 u203

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u201 : total V201 = 24231225 :=
  total_step D201 V202 0 24231225 b201 u202

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u200 : total V200 = 24231225 :=
  total_step D200 V201 0 24231225 b200 u201

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u199 : total V199 = 24297681 :=
  total_step D199 V200 66456 24231225 b199 u200

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u198 : total V198 = 24297843 :=
  total_step D198 V199 162 24297681 b198 u199

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u197 : total V197 = 24297843 :=
  total_step D197 V198 0 24297843 b197 u198

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u196 : total V196 = 24312362 :=
  total_step D196 V197 14519 24297843 b196 u197

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u195 : total V195 = 24406080 :=
  total_step D195 V196 93718 24312362 b195 u196

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u194 : total V194 = 24406176 :=
  total_step D194 V195 96 24406080 b194 u195

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u193 : total V193 = 24406177 :=
  total_step D193 V194 1 24406176 b193 u194

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u192 : total V192 = 24406178 :=
  total_step D192 V193 1 24406177 b192 u193

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u191 : total V191 = 24414986 :=
  total_step D191 V192 8808 24406178 b191 u192

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u190 : total V190 = 24414992 :=
  total_step D190 V191 6 24414986 b190 u191

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u189 : total V189 = 24414993 :=
  total_step D189 V190 1 24414992 b189 u190

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u188 : total V188 = 24419513 :=
  total_step D188 V189 4520 24414993 b188 u189

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u187 : total V187 = 24422265 :=
  total_step D187 V188 2752 24419513 b187 u188

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u186 : total V186 = 24422265 :=
  total_step D186 V187 0 24422265 b186 u187

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u185 : total V185 = 24422265 :=
  total_step D185 V186 0 24422265 b185 u186

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u184 : total V184 = 24444081 :=
  total_step D184 V185 21816 24422265 b184 u185

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u183 : total V183 = 24444243 :=
  total_step D183 V184 162 24444081 b183 u184

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u182 : total V182 = 24444243 :=
  total_step D182 V183 0 24444243 b182 u183

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u181 : total V181 = 24453290 :=
  total_step D181 V182 9047 24444243 b181 u182

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u180 : total V180 = 24484656 :=
  total_step D180 V181 31366 24453290 b180 u181

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u179 : total V179 = 35820406 :=
  total_step D179 V180 11335750 24484656 b179 u180

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u178 : total V178 = 35936206 :=
  total_step D178 V179 115800 35820406 b178 u179

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u177 : total V177 = 35945014 :=
  total_step D177 V178 8808 35936206 b177 u178

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u176 : total V176 = 135210762 :=
  total_step D176 V177 99265748 35945014 b176 u177

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u175 : total V175 = 135750880 :=
  total_step D175 V176 540118 135210762 b175 u176

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u174 : total V174 = 135753676 :=
  total_step D174 V175 2796 135750880 b174 u175

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u173 : total V173 = 203866544 :=
  total_step D173 V174 68112868 135753676 b173 u174

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u172 : total V172 = 242170794 :=
  total_step D172 V173 38304250 203866544 b172 u173

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u171 : total V171 = 242170794 :=
  total_step D171 V172 0 242170794 b171 u172

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u170 : total V170 = 242170794 :=
  total_step D170 V171 0 242170794 b170 u171

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u169 : total V169 = 417518850 :=
  total_step D169 V170 175348056 242170794 b169 u170

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u168 : total V168 = 430842798 :=
  total_step D168 V169 13323948 417518850 b168 u169

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u167 : total V167 = 430842798 :=
  total_step D167 V168 0 430842798 b167 u168

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u166 : total V166 = 552467312 :=
  total_step D166 V167 121624514 430842798 b166 u167

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u165 : total V165 = 907797001 :=
  total_step D165 V166 355329689 552467312 b165 u166

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u164 : total V164 = 907798121 :=
  total_step D164 V165 1120 907797001 b164 u165

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u163 : total V163 = 907798127 :=
  total_step D163 V164 6 907798121 b163 u164

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u162 : total V162 = 907798133 :=
  total_step D162 V163 6 907798127 b162 u163

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u161 : total V161 = 907844139 :=
  total_step D161 V162 46006 907798133 b161 u162

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u160 : total V160 = 926649779 :=
  total_step D160 V161 18805640 907844139 b160 u161

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u159 : total V159 = 926869403 :=
  total_step D159 V160 219624 926649779 b159 u160

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u158 : total V158 = 926922393 :=
  total_step D158 V159 52990 926869403 b158 u159

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u157 : total V157 = 926945593 :=
  total_step D157 V158 23200 926922393 b157 u158

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u156 : total V156 = 927006649 :=
  total_step D156 V157 61056 926945593 b156 u157

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u155 : total V155 = 927006649 :=
  total_step D155 V156 0 927006649 b155 u156

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u154 : total V154 = 927247663 :=
  total_step D154 V155 241014 927006649 b154 u155

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u153 : total V153 = 927637103 :=
  total_step D153 V154 389440 927247663 b153 u154

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u152 : total V152 = 927745463 :=
  total_step D152 V153 108360 927637103 b152 u153

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u151 : total V151 = 927835693 :=
  total_step D151 V152 90230 927745463 b151 u152

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u150 : total V150 = 1131441483 :=
  total_step D150 V151 203605790 927835693 b150 u151

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u149 : total V149 = 1131441579 :=
  total_step D149 V150 96 1131441483 b149 u150

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u148 : total V148 = 1131441580 :=
  total_step D148 V149 1 1131441579 b148 u149

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u147 : total V147 = 1131441581 :=
  total_step D147 V148 1 1131441580 b147 u148

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u146 : total V146 = 1131444377 :=
  total_step D146 V147 2796 1131441581 b146 u147

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u145 : total V145 = 1131465353 :=
  total_step D145 V146 20976 1131444377 b145 u146

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u144 : total V144 = 1131465490 :=
  total_step D144 V145 137 1131465353 b144 u145

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u143 : total V143 = 1131468982 :=
  total_step D143 V144 3492 1131465490 b143 u144

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u142 : total V142 = 1131470726 :=
  total_step D142 V143 1744 1131468982 b142 u143

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u141 : total V141 = 1131470798 :=
  total_step D141 V142 72 1131470726 b141 u142

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u140 : total V140 = 1131470798 :=
  total_step D140 V141 0 1131470798 b140 u141

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u139 : total V139 = 1131487430 :=
  total_step D139 V140 16632 1131470798 b139 u140

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u138 : total V138 = 1131489310 :=
  total_step D138 V139 1880 1131487430 b138 u139

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u137 : total V137 = 1131489454 :=
  total_step D137 V138 144 1131489310 b137 u138

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u136 : total V136 = 1131496509 :=
  total_step D136 V137 7055 1131489454 b136 u137

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u135 : total V135 = 1132731219 :=
  total_step D135 V136 1234710 1131496509 b135 u136

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u134 : total V134 = 1155735831 :=
  total_step D134 V135 23004612 1132731219 b134 u135

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u133 : total V133 = 1155901167 :=
  total_step D133 V134 165336 1155735831 b133 u134

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u132 : total V132 = 1155906371 :=
  total_step D132 V133 5204 1155901167 b132 u133

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u131 : total V131 = 1309030663 :=
  total_step D131 V132 153124292 1155906371 b131 u132

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u130 : total V130 = 1310519025 :=
  total_step D130 V131 1488362 1309030663 b130 u131

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u129 : total V129 = 1310522621 :=
  total_step D129 V130 3596 1310519025 b129 u130

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u128 : total V128 = 1357920257 :=
  total_step D128 V129 47397636 1310522621 b128 u129

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u127 : total V127 = 1382894517 :=
  total_step D127 V128 24974260 1357920257 b127 u128

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u126 : total V126 = 1382894589 :=
  total_step D126 V127 72 1382894517 b126 u127

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u125 : total V125 = 1382894589 :=
  total_step D125 V126 0 1382894589 b125 u126

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u124 : total V124 = 1558985895 :=
  total_step D124 V125 176091306 1382894589 b124 u125

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u123 : total V123 = 1581224777 :=
  total_step D123 V124 22238882 1558985895 b123 u124

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u122 : total V122 = 1581224921 :=
  total_step D122 V123 144 1581224777 b122 u123

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u121 : total V121 = 1632227181 :=
  total_step D121 V122 51002260 1581224921 b121 u122

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u120 : total V120 = 1984192799 :=
  total_step D120 V121 351965618 1632227181 b120 u121

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u119 : total V119 = 1998396439 :=
  total_step D119 V120 14203640 1984192799 b119 u120

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u118 : total V118 = 1998500775 :=
  total_step D118 V119 104336 1998396439 b118 u119

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u117 : total V117 = 1998503959 :=
  total_step D117 V118 3184 1998500775 b117 u118

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u116 : total V116 = 2090306717 :=
  total_step D116 V117 91802758 1998503959 b116 u117

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u115 : total V115 = 2091110757 :=
  total_step D115 V116 804040 2090306717 b115 u116

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u114 : total V114 = 2091112501 :=
  total_step D114 V115 1744 2091110757 b114 u115

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u113 : total V113 = 2118742261 :=
  total_step D113 V114 27629760 2091112501 b113 u114

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u112 : total V112 = 2133548781 :=
  total_step D112 V113 14806520 2118742261 b112 u113

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u111 : total V111 = 2133548781 :=
  total_step D111 V112 0 2133548781 b111 u112

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u110 : total V110 = 2133548781 :=
  total_step D110 V111 0 2133548781 b110 u111

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u109 : total V109 = 2225962883 :=
  total_step D109 V110 92414102 2133548781 b109 u110

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u108 : total V108 = 2239743511 :=
  total_step D108 V109 13780628 2225962883 b108 u109

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u107 : total V107 = 2239743511 :=
  total_step D107 V108 0 2239743511 b107 u108

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u106 : total V106 = 2268618527 :=
  total_step D106 V107 28875016 2239743511 b106 u107

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u105 : total V105 = 2452694783 :=
  total_step D105 V106 184076256 2268618527 b105 u106

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u104 : total V104 = 2452694783 :=
  total_step D104 V105 0 2452694783 b104 u105

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u103 : total V103 = 2452694783 :=
  total_step D103 V104 0 2452694783 b103 u104

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u102 : total V102 = 2452694783 :=
  total_step D102 V103 0 2452694783 b102 u103

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u101 : total V101 = 2452694783 :=
  total_step D101 V102 0 2452694783 b101 u102

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u100 : total V100 = 2452764335 :=
  total_step D100 V101 69552 2452694783 b100 u101

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u99 : total V99 = 2452765055 :=
  total_step D99 V100 720 2452764335 b99 u100

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u98 : total V98 = 2452765091 :=
  total_step D98 V99 36 2452765055 b98 u99

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u97 : total V97 = 2452765091 :=
  total_step D97 V98 0 2452765091 b97 u98

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u96 : total V96 = 2452896184 :=
  total_step D96 V97 131093 2452765091 b96 u97

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u95 : total V95 = 2452896184 :=
  total_step D95 V96 0 2452896184 b95 u96

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u94 : total V94 = 2452896184 :=
  total_step D94 V95 0 2452896184 b94 u95

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u93 : total V93 = 2452896184 :=
  total_step D93 V94 0 2452896184 b93 u94

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u92 : total V92 = 2453122500 :=
  total_step D92 V93 226316 2452896184 b92 u93

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u91 : total V91 = 2453122500 :=
  total_step D91 V92 0 2453122500 b91 u92

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u90 : total V90 = 2456329123 :=
  total_step D90 V91 3206623 2453122500 b90 u91

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u89 : total V89 = 2456329123 :=
  total_step D89 V90 0 2456329123 b89 u90

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u88 : total V88 = 2456329123 :=
  total_step D88 V89 0 2456329123 b88 u89

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u87 : total V87 = 2456329123 :=
  total_step D87 V88 0 2456329123 b87 u88

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u86 : total V86 = 2456329123 :=
  total_step D86 V87 0 2456329123 b86 u87

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u85 : total V85 = 2456329123 :=
  total_step D85 V86 0 2456329123 b85 u86

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u84 : total V84 = 2456329123 :=
  total_step D84 V85 0 2456329123 b84 u85

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u83 : total V83 = 2456330095 :=
  total_step D83 V84 972 2456329123 b83 u84

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u82 : total V82 = 2456330095 :=
  total_step D82 V83 0 2456330095 b82 u83

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u81 : total V81 = 2456330095 :=
  total_step D81 V82 0 2456330095 b81 u82

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u80 : total V80 = 2456384824 :=
  total_step D80 V81 54729 2456330095 b80 u81

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u79 : total V79 = 2456384824 :=
  total_step D79 V80 0 2456384824 b79 u80

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u78 : total V78 = 2456384824 :=
  total_step D78 V79 0 2456384824 b78 u79

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u77 : total V77 = 2456384824 :=
  total_step D77 V78 0 2456384824 b77 u78

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u76 : total V76 = 2456534108 :=
  total_step D76 V77 149284 2456384824 b76 u77

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u75 : total V75 = 2456534108 :=
  total_step D75 V76 0 2456534108 b75 u76

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u74 : total V74 = 2552077962 :=
  total_step D74 V75 95543854 2456534108 b74 u75

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u73 : total V73 = 2553327870 :=
  total_step D73 V74 1249908 2552077962 b73 u74

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u72 : total V72 = 2553355986 :=
  total_step D72 V73 28116 2553327870 b72 u73

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u71 : total V71 = 3003365410 :=
  total_step D71 V72 450009424 2553355986 b71 u72

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u70 : total V70 = 3009006576 :=
  total_step D70 V71 5641166 3003365410 b70 u71

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u69 : total V69 = 3009023208 :=
  total_step D69 V70 16632 3009006576 b69 u70

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u68 : total V68 = 3257993562 :=
  total_step D68 V69 248970354 3009023208 b68 u69

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u67 : total V67 = 3377935984 :=
  total_step D67 V68 119942422 3257993562 b67 u68

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u66 : total V66 = 3377956396 :=
  total_step D66 V67 20412 3377935984 b66 u67

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u65 : total V65 = 3377956396 :=
  total_step D65 V66 0 3377956396 b65 u66

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u64 : total V64 = 3974711556 :=
  total_step D64 V65 596755160 3377956396 b64 u65

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u63 : total V63 = 4067233744 :=
  total_step D63 V64 92522188 3974711556 b63 u64

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u62 : total V62 = 4067233744 :=
  total_step D62 V63 0 4067233744 b62 u63

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u61 : total V61 = 4366781540 :=
  total_step D61 V62 299547796 4067233744 b61 u62

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u60 : total V60 = 5798228395 :=
  total_step D60 V61 1431446855 4366781540 b60 u61

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u59 : total V59 = 5798318555 :=
  total_step D59 V60 90160 5798228395 b59 u60

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u58 : total V58 = 5798318969 :=
  total_step D58 V59 414 5798318555 b58 u59

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u57 : total V57 = 5798319131 :=
  total_step D57 V58 162 5798318969 b57 u58

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u56 : total V56 = 5802753547 :=
  total_step D56 V57 4434416 5798319131 b56 u57

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u55 : total V55 = 5803688827 :=
  total_step D55 V56 935280 5802753547 b55 u56

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u54 : total V54 = 5803717803 :=
  total_step D54 V55 28976 5803688827 b54 u55

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u53 : total V53 = 5805517825 :=
  total_step D53 V54 1800022 5803717803 b53 u54

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u52 : total V52 = 5806608785 :=
  total_step D52 V53 1090960 5805517825 b52 u53

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u51 : total V51 = 5806608785 :=
  total_step D51 V52 0 5806608785 b51 u52

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u50 : total V50 = 5806608785 :=
  total_step D50 V51 0 5806608785 b50 u51

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u49 : total V49 = 5819233401 :=
  total_step D49 V50 12624616 5806608785 b49 u50

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u48 : total V48 = 5820346985 :=
  total_step D48 V49 1113584 5819233401 b48 u49

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u47 : total V47 = 5820346985 :=
  total_step D47 V48 0 5820346985 b47 u48

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u46 : total V46 = 5823908907 :=
  total_step D46 V47 3561922 5820346985 b46 u47

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u45 : total V45 = 5877877193 :=
  total_step D45 V46 53968286 5823908907 b45 u46

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u44 : total V44 = 5877877193 :=
  total_step D44 V45 0 5877877193 b44 u45

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u43 : total V43 = 5877877193 :=
  total_step D43 V44 0 5877877193 b43 u44

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u42 : total V42 = 5877877193 :=
  total_step D42 V43 0 5877877193 b42 u43

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u41 : total V41 = 5877877193 :=
  total_step D41 V42 0 5877877193 b41 u42

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u40 : total V40 = 5877884393 :=
  total_step D40 V41 7200 5877877193 b40 u41

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u39 : total V39 = 5877884393 :=
  total_step D39 V40 0 5877884393 b39 u40

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u38 : total V38 = 5877884393 :=
  total_step D38 V39 0 5877884393 b38 u39

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u37 : total V37 = 5877884393 :=
  total_step D37 V38 0 5877884393 b37 u38

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u36 : total V36 = 5877906461 :=
  total_step D36 V37 22068 5877884393 b36 u37

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u35 : total V35 = 5877906461 :=
  total_step D35 V36 0 5877906461 b35 u36

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u34 : total V34 = 5877906461 :=
  total_step D34 V35 0 5877906461 b34 u35

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u33 : total V33 = 5877906461 :=
  total_step D33 V34 0 5877906461 b33 u34

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u32 : total V32 = 5878030108 :=
  total_step D32 V33 123647 5877906461 b32 u33

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u31 : total V31 = 5878030108 :=
  total_step D31 V32 0 5878030108 b31 u32

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u30 : total V30 = 5878511160 :=
  total_step D30 V31 481052 5878030108 b30 u31

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u29 : total V29 = 5926614384 :=
  total_step D29 V30 48103224 5878511160 b29 u30

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u28 : total V28 = 5926962025 :=
  total_step D28 V29 347641 5926614384 b28 u29

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u27 : total V27 = 5926971832 :=
  total_step D27 V28 9807 5926962025 b27 u28

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u26 : total V26 = 6242415930 :=
  total_step D26 V27 315444098 5926971832 b26 u27

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u25 : total V25 = 6245710840 :=
  total_step D25 V26 3294910 6242415930 b25 u26

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u24 : total V24 = 6245717895 :=
  total_step D24 V25 7055 6245710840 b24 u25

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u23 : total V23 = 6340246145 :=
  total_step D23 V24 94528250 6245717895 b23 u24

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u22 : total V22 = 6390180201 :=
  total_step D22 V23 49934056 6340246145 b22 u23

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u21 : total V21 = 6390180201 :=
  total_step D21 V22 0 6390180201 b21 u22

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u20 : total V20 = 6390197197 :=
  total_step D20 V21 16996 6390180201 b20 u21

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u19 : total V19 = 6722287197 :=
  total_step D19 V20 332090000 6390197197 b19 u20

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u18 : total V18 = 6773400299 :=
  total_step D18 V19 51113102 6722287197 b18 u19

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u17 : total V17 = 6773400299 :=
  total_step D17 V18 0 6773400299 b17 u18

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u16 : total V16 = 6879527639 :=
  total_step D16 V17 106127340 6773400299 b16 u17

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u15 : total V15 = 7607577925 :=
  total_step D15 V16 728050286 6879527639 b15 u16

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u14 : total V14 = 7645930469 :=
  total_step D14 V15 38352544 7607577925 b14 u15

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u13 : total V13 = 7646367589 :=
  total_step D13 V14 437120 7645930469 b13 u14

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u12 : total V12 = 7646399203 :=
  total_step D12 V13 31614 7646367589 b12 u13

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u11 : total V11 = 8103294040 :=
  total_step D11 V12 456894837 7646399203 b11 u12

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u10 : total V10 = 8627078734 :=
  total_step D10 V11 523784694 8103294040 b10 u11

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u9 : total V9 = 8637652660 :=
  total_step D9 V10 10573926 8627078734 b9 u10

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u8 : total V8 = 9019039960 :=
  total_step D8 V9 381387300 8637652660 b8 u9

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u7 : total V7 = 9216634808 :=
  total_step D7 V8 197594848 9019039960 b7 u8

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u6 : total V6 = 9222809487 :=
  total_step D6 V7 6174679 9216634808 b6 u7

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u5 : total V5 = 9222809487 :=
  total_step D5 V6 0 9222809487 b5 u6

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u4 : total V4 = 10683073770 :=
  total_step D4 V5 1460264283 9222809487 b4 u5

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u3 : total V3 = 10782990300 :=
  total_step D3 V4 99916530 10683073770 b3 u4

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u2 : total V2 = 10792579840 :=
  total_step D2 V3 9589540 10782990300 b2 u3

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u1 : total V1 = 11521866894 :=
  total_step D1 V2 729287054 10792579840 b1 u2

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem u0 : total V0 = 30759257448 :=
  total_step D0 V1 19237390554 11521866894 b0 u1

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
theorem patternCount_eq : patternCount = 30759257448 :=
  (congrArg total dominos_eq).trans u0


set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private def usable (bound : Nat) (es : List Entry) : Bool :=
  decide (es.length ≤ bound ∧ es.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ es, t.1 < bound)

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
theorem domino_invariant (d : List Entry) (hd : d ∈ dominos) :
    d.length ≤ 225 ∧ d.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ d, t.1 < 225 := by
  have hh : dominos.all (usable 225) = true := by
    rw [dominos_eq]
    decide +kernel
  simpa [usable] using List.all_eq_true.mp hh d hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
theorem profile_invariant (z : Nat) (hz : z < 15) (p : Nat × List Entry)
    (hp : p ∈ profile (byFace z)) : p.2.length ≤ 15 ∧ p.2.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ p.2, t.1 < 15 := by
  have hh : ((List.range 15).map fun n => profile (byFace n)).all
      (fun ps => ps.all (fun v => usable 15 v.2)) = true := by
    simp only [r15, List.map_cons, List.map_nil, f0e, f1e, f2e, f3e, f4e, f5e, f6e, f7e, f8e, f9e, f10e, f11e, f12e, f13e, f14e]
    decide +kernel
  have hs := List.all_eq_true.mp hh (profile (byFace z)) (List.mem_map.mpr ⟨z, List.mem_range.mpr hz,rfl⟩)
  simpa [usable] using List.all_eq_true.mp hs p hp


set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
theorem octants_length : octants.length = 378 := by rw [allO_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
theorem local_bounds (o : Octant) (ho : o ∈ octants) :
    o.x < 15 ∧ o.y < 15 ∧ o.z < 15 ∧ 2 ≤ o.short ∧ o.short ≤ 5 ∧ o.hand ≤ 1 := by
  have h : octants.all (fun v => decide (v.x < 15 ∧ v.y < 15 ∧ v.z < 15 ∧
      2 ≤ v.short ∧ v.short ≤ 5 ∧ v.hand ≤ 1)) = true := by rw [allO_eq]; decide +kernel
  simpa using List.all_eq_true.mp h o ho


end PaintedCube

/- ArithmeticRow -/
namespace PaintedCube.LocalConfigurations

def fromArithmetic (o : PaintedCube.Octant) : Features := ⟨o.x,o.y,o.z,o.short,o.hand⟩

theorem arithmetic_table : geometryRows.map features = octants.map fromArithmetic := by
  rw [feature_correspondence,allO_eq]
  decide +kernel

def rowIndex : Fin 378 ≃ Fin octants.length := finCongr octants_length.symm

theorem arithmetic_row (i : Fin 378) :
    features (localRow i) = fromArithmetic (octants.get (rowIndex i)) := by
  have h := (List.ext_getElem_iff.mp arithmetic_table).2 i.val
    (by simpa only [List.length_map,rows_length] using i.isLt)
    (by simpa only [List.length_map,octants_length] using i.isLt)
  simpa [localRow, rowIndex, List.get_eq_getElem] using h

end PaintedCube.LocalConfigurations

/- Finite contractions and the inventory coefficient -/
namespace PaintedCube.Contraction

open scoped BigOperators

variable {R K A B : Type*} [CommSemiring R] [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]

/- Sum of weights of the elements carrying one label. -/
def bucket (label : A → K) (wt : A → R) (k : K) : R :=
  ∑ a : A, if k = label a then wt a else 0

/- Contracting two grouped populations along their common label gives the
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

/- Three internal face labels of a local choice, in world x,y,z order. -/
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

/- Table for an x-aligned pair. It retains the ordered pairs of its z and y
labels, and tests the common x interface in pairWeight. -/
def domino (e : Labels O F) (f g : O → R) (z y : FacePair F) : R :=
  bucket (pairLabel e.y) (fun p => if z = pairLabel e.z p then pairWeight e f g p else 0) y

/- Table for a y-aligned pair of x-pairs. -/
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

/- Weight of the eight explicit local choices, arranged as two z-slabs;
each slab is two y-neighbors, each y-position contains two x-neighbors. -/
def cubeWeight (e : Labels O F) (f g : O → R) (a b : Slab O) : R :=
  if slabZ e a = slabZ e b then slabWeight e f g a * slabWeight e g f b else 0

/- The sum over all ordered eight-tuples, with all twelve interface tests,
equals the contraction with four boundary z labels left until the final step. -/
theorem cube_contraction (e : Labels O F) (f g : O → R) :
    (∑ a : Slab O, ∑ b : Slab O, cubeWeight e f g a b) =
      ∑ u : FacePair F, ∑ v : FacePair F, slab e f g u v * slab e g f u v := by
  calc
    _ = ∑ z : FacePair F × FacePair F, bucket (slabZ e) (slabWeight e f g) z * bucket (slabZ e) (slabWeight e g f) z :=
      (contract_label (slabZ e) (slabZ e) (slabWeight e f g) (slabWeight e g f)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [slab_is_bucket]

/- All twelve interfaces, grouped as the four x contacts, two pairs of y contacts,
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

/- With four z-face labels fixed, this is the family whose inventory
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



end Cube
end PaintedCube.Contraction
namespace PaintedCube.Contraction

open scoped BigOperators

abbrev Sides := Fin 2 × Fin 2 × Fin 2

variable {O F : Type*}

/- Coordinates are x,y,z. In the nested pair representation, z indexes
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

/- The two octants meeting at each coordinate plane have equal projected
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

/- Local coordinates in octant s are reflected in every upper-half axis. -/
def oddSide (s : Sides) : Bool := (s.1.val + s.2.1.val + s.2.2.val) % 2 == 1

def gradeSum (f g : O → ℕ) (a : Sides → O) : ℕ :=
  ∑ s : Sides, if oddSide s then g (a s) else f (a s)

theorem gradeSum_eq (f g : O → ℕ) (a : Sides → O) :
    gradeSum f g a = exponent f g (groupSides a).1 (groupSides a).2 := by
  simp [gradeSum, groupSides, exponent, Fintype.sum_prod_type, Fin.sum_univ_two, oddSide]
  ac_rfl

def handAt (hand : O → ℕ) (a : Sides → O) (s : Sides) : ℕ :=
  if oddSide s then 1 - hand (a s) else hand (a s)

/- Every octant contributes at least two doubled short-side units; its chosen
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

/- With fewer than `b` terms, the base-`b` digit records the exact multiplicity. -/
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

/- With a power-of-two base, projection can use a right bit shift. -/
theorem bitDigit_eq_count (width k : Nat) (xs : List Nat) (h : xs.length < 2^width) :
    ((packed (2^width) xs >>> (width*k)) % (2^width)) = xs.count k := by
  simpa [Nat.shiftRight_eq_div_pow, ← pow_mul] using digit_eq_count (2^width) k xs h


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

/- The number of compatible choices at one inventory grade, computed by summing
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

/- The inputs are actual indexed local choices with independently specified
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


end PaintedCube.Contraction


namespace PaintedCube.Contraction
open scoped BigOperators
variable {O F R : Type*} [Fintype O] [Fintype F] [DecidableEq F] [CommSemiring R]

/- The weighted histogram of occurrences in one complete face-label cell. -/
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

end PaintedCube.Contraction

/- Indexed -/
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

end PaintedCube.Indexed

/- SparseDense -/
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

/- The merge's explicit sparse Cartesian sum equals the ordinary densely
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

end PaintedCube

/- PaintedLookup -/
namespace PaintedCube

theorem keyed_mem {β : Type} (xs : List Nat) (f : Nat → Option β) (k : Nat) (v : β) :
    (k,v) ∈ keyed xs f ↔ k ∈ xs ∧ f k = some v := by
  rw [keyed, List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,he⟩
    cases hh : f i with
    | none => simp [hh] at he
    | some w =>
      simp [hh] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨hi,hh⟩
  · rintro ⟨hk,hf⟩
    exact ⟨k,hk,by simp [hf]⟩

theorem mem_profile (os : List Octant) (y : Nat) (r : List Entry) :
    (y,r) ∈ profile os ↔ y < 15 ∧ ¬ (localRow os y).isEmpty ∧ r = line os y := by
  rw [profile_keyed, keyed_mem]
  by_cases h : (localRow os y).isEmpty <;> simp [h, eq_comm]

theorem line_of_empty (os : List Octant) (y : Nat) (h : (localRow os y).isEmpty) :
    line os y = [] := by
  have he := List.isEmpty_iff.mp h
  simp [line, keyed, localCell, he]

theorem profile_get_line (os : List Octant) {y : Nat} (h : y < 15) :
    ((profile os).lookup y).getD [] = line os y := by
  rw [profile_keyed, keyed_lookup, if_pos (List.mem_range.mpr h)]
  by_cases hh : (localRow os y).isEmpty
  · simp [hh, line_of_empty os y hh]
  · simp [hh]

private theorem lookup_from_members {β : Type} (ds : List (Nat × β)) (key : Nat) (o : Option β)
    (h : ∀ v, (key,v) ∈ ds ↔ o = some v) : ds.lookup key = o := by
  cases hl : ds.lookup key with
  | none =>
    cases hv : o with
    | none => rfl
    | some v =>
      have hm := (h v).mpr hv
      have hn := List.lookup_eq_none_iff.mp hl (key,v) hm
      simp at hn
  | some v =>
    obtain ⟨l,r,ee,_⟩ := List.lookup_eq_some_iff.mp hl
    exact ((h v).mp (by rw [ee]; simp)).symm

private theorem pair_mem_domino (os ps : List Octant) {y v : Nat} (hy : y < 15) (hv : v < 15)
    (p : Nat × Nat) :
    (15*y+v,p) ∈ domino (profile os) (profile ps) ↔
      p = slabAux 30 (line os y) (line ps v) (0,0) ∧ p ≠ (0,0) := by
  constructor
  · intro hm
    obtain ⟨⟨i,a⟩,ha,hh⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨j,b⟩,hb,ht⟩ := List.mem_filterMap.mp hh
    obtain ⟨_,_,rfl⟩ := (mem_profile os i a).mp ha
    obtain ⟨hj,_,rfl⟩ := (mem_profile ps j b).mp hb
    change (match slabAux 30 (line os i) (line ps j) (0,0) with
      | (f,g) => if f == 0 && g == 0 then none else some (15*i+j,f,g)) = _ at ht
    generalize he : slabAux 30 (line os i) (line ps j) (0,0) = q at ht
    obtain ⟨f,g⟩ := q
    change (if f == 0 && g == 0 then none else some (15*i+j,f,g)) = some (15*y+v,p) at ht
    split at ht
    · contradiction
    · rename_i hn
      obtain ⟨hcode,hpq⟩ := Prod.mk.inj (Option.some.inj ht)
      have hi : i = y := by omega
      have hjv : j = v := by omega
      subst i; subst j
      refine ⟨hpq.symm.trans he.symm, ?_⟩
      intro hz
      rw [hz] at hpq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpq
      contradiction
  · rintro ⟨rfl,hn⟩
    have hA : ¬ (localRow os y).isEmpty := by
      intro h
      apply hn
      rw [line_of_empty os y h]
      rfl
    have hB : ¬ (localRow ps v).isEmpty := by
      intro h
      apply hn
      rw [line_of_empty ps v h]
      cases line os y <;> rfl
    apply List.mem_flatMap.mpr
    refine ⟨(y,line os y), (mem_profile os y _).mpr ⟨hy,hA,rfl⟩, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨(v,line ps v), (mem_profile ps v _).mpr ⟨hv,hB,rfl⟩, ?_⟩
    change (match slabAux 30 (line os y) (line ps v) (0,0) with
      | (f,g) => if f == 0 && g == 0 then none else some (15*y+v,f,g)) = _
    generalize he : slabAux 30 (line os y) (line ps v) (0,0) = q at *
    obtain ⟨f,g⟩ := q
    change (if f == 0 && g == 0 then none else some (15*y+v,f,g)) = some (15*y+v,f,g)
    have hh : ¬ (f = 0 ∧ g = 0) := by rintro ⟨rfl,rfl⟩; exact hn rfl
    simp [hh]

theorem domino_lookup (os ps : List Octant) {y v : Nat} (hy : y < 15) (hv : v < 15) :
    ((domino (profile os) (profile ps)).lookup (15*y+v)).getD (0,0) =
      slabAux 30 (((profile os).lookup y).getD []) (((profile ps).lookup v).getD []) (0,0) := by
  rw [profile_get_line os hy, profile_get_line ps hv]
  let u := slabAux 30 (line os y) (line ps v) (0,0)
  have h := lookup_from_members (domino (profile os) (profile ps)) (15*y+v)
    (if u = (0,0) then none else some u) (by
      intro p
      rw [pair_mem_domino os ps hy hv]
      change p = u ∧ p ≠ (0,0) ↔ _
      by_cases hu : u = (0,0)
      · simp [hu]
      · simp [hu, eq_comm]
        rintro rfl
        exact hu)
  rw [h]
  change (if u = (0,0) then none else some u).getD (0,0) = u
  split <;> simp_all


end PaintedCube

/- DenseStage -/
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

end PaintedCube.Indexed

/- Evaluation of the indexed count -/
namespace PaintedCube.Indexed
open scoped BigOperators

private theorem certificates : TableCertificates where
  valid := by
    intro o ho
    have h := local_bounds o ho
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  profileRows z p hp := profile_invariant z.val z.isLt p hp
  dominoRows := domino_invariant

/- An assignment chooses one of the 378 local tilings at every geometric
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

end PaintedCube.Indexed

/- PhysicalResult -/
namespace PaintedCube.LocalConfigurations
open CubeGeometry

def serialize : (Side → Fin 378) ≃ (Contraction.Sides → Indexed.Choice) where
  toFun a s := rowIndex (a s)
  invFun a s := rowIndex.symm (a s)
  left_inv a := funext fun s => rowIndex.symm_apply_apply (a s)
  right_inv a := funext fun s => rowIndex.apply_symm_apply (a s)

private theorem axes_match (i : Fin 378) :
    label i 0 = Indexed.labels.x (rowIndex i) ∧
    label i 1 = Indexed.labels.y (rowIndex i) ∧ label i 2 = Indexed.labels.z (rowIndex i) := by
  let o := octants.get (rowIndex i)
  have ho := local_bounds o (List.get_mem _ _)
  have eq := arithmetic_row i
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩
  · change (features (localRow i)).x = o.x % 15
    rw [Nat.mod_eq_of_lt ho.1]
    exact congrArg Features.x eq
  · change (features (localRow i)).y = o.y % 15
    rw [Nat.mod_eq_of_lt ho.2.1]
    exact congrArg Features.y eq
  · change (features (localRow i)).z = o.z % 15
    rw [Nat.mod_eq_of_lt ho.2.2.1]
    exact congrArg Features.z eq

def accepted (a : Contraction.Sides → Indexed.Choice) : Prop :=
  Contraction.worldSeams Indexed.labels a ∧
  (∑ s : Contraction.Sides, Indexed.short (a s)) = 24 ∧
  (∑ s : Contraction.Sides, Contraction.handAt Indexed.hand a s) = 4

theorem accepted_iff (a : Side → Fin 378) :
    Seams a ∧ Scores a ↔ accepted (serialize a) := by
  have x (i : Fin 378) := (axes_match i).1
  have y (i : Fin 378) := (axes_match i).2.1
  have z (i : Fin 378) := (axes_match i).2.2
  have s (i : Fin 378) : (features (localRow i)).short = Indexed.short (rowIndex i) :=
    congrArg Features.short (arithmetic_row i)
  have h (i : Fin 378) : (features (localRow i)).hand = Indexed.hand (rowIndex i) :=
    congrArg Features.hand (arithmetic_row i)
  simp only [Seams,Scores,accepted,Contraction.worldSeams,Contraction.handAt,x,y,z,s,h]
  rfl

noncomputable def legalAssignments :
    {a : Side → Fin 378 // Seams a ∧ Scores a} ≃ {a // accepted a} where
  toFun v := ⟨serialize v.val,(accepted_iff _).mp v.property⟩
  invFun v := ⟨serialize.symm v.val,(accepted_iff _).mpr (by simpa using v.property)⟩
  left_inv v := Subtype.ext (serialize.symm_apply_apply v.val)
  right_inv v := Subtype.ext (serialize.apply_symm_apply v.val)

theorem geometric_count : Nat.card {P // GlobalCover P ∧ GlobalInventory P} = 30759257448 := by
  classical
  rw [global_card,Nat.card_congr legalAssignments,Nat.card_eq_fintype_card]
  apply Eq.trans _ Indexed.coordinate_count_value
  apply Fintype.card_of_subtype
  intro a
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ a)

end PaintedCube.LocalConfigurations

/- Coordinates of a source placement -/
namespace OMA.S_mo_311875

private theorem spatial_coord : ∀ (s : CubeGeometry.Side) (c : CubeGeometry.Cell) (a : Axis),
    coord (CubeGeometry.globalCell (s,c)) a = CubeGeometry.inward (CubeGeometry.coord s a)
      (CubeGeometry.coord c a) := by
  simp only [Prod.forall]
  decide +kernel

theorem contains_equiv (p : Brick) (s : CubeGeometry.Side) (c : CubeGeometry.Cell) :
    containsCell p (CubeGeometry.globalCell (s,c)) ↔ CubeGeometry.inBrick p s c := by
  have ax : axes = CubeGeometry.axes := rfl
  unfold containsCell CubeGeometry.inBrick
  rw [ax]
  generalize CubeGeometry.axes p.1 = dirs
  obtain ⟨l,w,t⟩ := dirs
  dsimp only
  simp only [spatial_coord]

theorem cover_equiv (T : Finset Brick) :
    (∀ c : Cell, ∃! p : Brick, p ∈ T ∧ containsCell p c) ↔
      CubeGeometry.GlobalCover (fun p => p ∈ T) := by
  constructor
  · intro h s c
    simpa only [contains_equiv] using h (CubeGeometry.globalCell (s,c))
  · intro h c
    obtain ⟨⟨s,v⟩,hh⟩ := CubeGeometry.cellEquiv.surjective c
    subst c
    change ∃! p, p ∈ T ∧ containsCell p (CubeGeometry.globalCell (s,v))
    simpa only [contains_equiv] using h s v

noncomputable def piecePredicate : Finset Brick ≃ (Brick → Prop) := by
  classical
  exact {
    toFun := fun T p => p ∈ T
    invFun := fun P => Finset.univ.filter P
    left_inv := fun T => by ext p; simp
    right_inv := fun P => by funext p; simp }

end OMA.S_mo_311875

/- StockCensusFast -/
namespace CubeGeometry.Census

open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance brickCellDecidable (p s c) : Decidable (inBrick p s c) := by
  unfold inBrick; dsimp; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mediumFace (p : Brick) : Nat := if p.2.2.1.val=0 ∨ p.2.2.1.val=4 then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kind (p : Brick) : Fin 5 :=
  if mediumFace p = 0 then (if shortFace p=0 then 0 else 2)
  else if shortFace p = 0 then 1 else if cornerOfHand p = 1 then 3 else 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def surfaceAt (c : Cell) : Nat :=
    (if c.1=0 then 1 else 0) + (if c.2.1=0 then 1 else 0) + (if c.2.2=0 then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mass (p : Brick) (w : Cell → Nat) : Nat :=
    ∑ s : Side, ∑ c : Cell, if inBrick p s c then w c else 0

/- In order, count volume, surface units and corners of one placed brick. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance (f : Fragment) (c : Cell) : Decidable (inFragment f c) := by unfold inFragment; dsimp; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rods (f : Fragment) : Nat := if f.2.1.val = 2 then 1 else 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def wallUnits (f : Fragment) : Nat :=
  rods f + (if f.2.1.val = 0 then 3 else 0) + 3 * localShort f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def atCorner (f : Fragment) : Nat := if f.2.1.val = 0 ∧ f.2.2.val = 0 then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def localMass (f : Fragment) (w : Cell → Nat) :=
  ∑ c : Cell, if inFragment f c then w c else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cutTotal (p : Brick) (f : Fragment → Nat) :=
  ∑ s : Side, if present s p then f (cut s p) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem local_census : ∀ f : Fragment,
    localMass f (fun _ => 1) = 3 * rods f ∧ localMass f surfaceAt = wallUnits f ∧
    localMass f (fun c => if c = (0,0,0) then 1 else 0) = atCorner f := by
  simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cut_census : ∀ p : Brick,
    cutTotal p (fun f => 3*rods f) = 6 ∧
    cutTotal p wallUnits = 2 + 3*mediumFace p + 6*shortFace p ∧
    cutTotal p atCorner = mediumFace p * shortFace p := by
  simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem brick_census (p : Brick) :
    mass p (fun _ => 1) = 6 ∧
    mass p surfaceAt = 2 + 3*mediumFace p + 6*shortFace p ∧
    mass p (fun c => if c = (0,0,0) then 1 else 0) = mediumFace p * shortFace p := by
  exact ⟨(mass_cut p _ _ (fun f => (local_census f).1)).trans (cut_census p).1,
    (mass_cut p _ _ (fun f => (local_census f).2.1)).trans (cut_census p).2.1,
    (mass_cut p _ _ (fun f => (local_census f).2.2)).trans (cut_census p).2.2⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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

/- Five stock totals in the order L, LM, LS, LMS-positive, LMS-negative. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def count (P : Brick → Prop) (k : Fin 5) : Nat := by
  classical exact ∑ p : Brick, if P p ∧ kind p = k then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def value (v0 v1 v2 v3 v4 : Nat) (k : Fin 5) : Nat :=
  match k.val with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem decode (P : Brick → Prop) [DecidablePred P] (f : Brick → Nat)
    (c0 c1 c2 c3 c4 : Nat) (h : ∀ p, f p = value c0 c1 c2 c3 c4 (kind p)) :
    (∑ p : Brick, if P p then f p else 0) =
    c0*count P 0 + c1*count P 1 + c2*count P 2 + c3*count P 3 + c4*count P 4 := by
  simp_rw [h]
  rw [by_kind]
  simp [Fin.sum_univ_succ, value, Nat.add_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem simple_census : ∀ p : Brick,
    value 6 6 6 6 6 (kind p) = 6 ∧
    value 2 5 8 11 11 (kind p) = 2 + 3*mediumFace p + 6*shortFace p ∧
    value 0 0 0 1 1 (kind p) = mediumFace p * shortFace p ∧
    value 0 0 1 1 1 (kind p) = shortFace p ∧
    value 0 0 0 1 0 (kind p) = cornerOfHand p := by
  simp only [Prod.forall]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem totals :
    (∑ _s : Side, ∑ _c : Cell, (1:Nat)) = 216 ∧
    (∑ _s : Side, ∑ c : Cell, surfaceAt c) = 216 ∧
    (∑ _s : Side, ∑ c : Cell, if c = (0,0,0) then 1 else 0) = 8 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def OriginalStock (P : Brick → Prop) : Prop :=
  count P 0 = 8 ∧ count P 1 = 16 ∧ count P 2 = 4 ∧ count P 3 = 4 ∧ count P 4 = 4

/- For a complete geometric cover, the two scores give precisely the five
physical multiplicities produced by the specified initial painting. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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


end CubeGeometry.Census

/- Equivalence with the source inventory -/
namespace OMA.S_mo_311875

set_option maxRecDepth 100000 in
theorem paint_type_eq : ∀ p : Brick, paintType p = CubeGeometry.Census.kind p := by
  simp only [Prod.forall]
  decide +kernel

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem valid_equiv (T : Finset Brick) :
    ValidAssembly T ↔ CubeGeometry.GlobalCover (fun p => p ∈ T) ∧
      CubeGeometry.GlobalInventory (fun p => p ∈ T) := by
  rw [ValidAssembly, cover_equiv, original_stock_equiv]
  constructor
  · rintro ⟨hc,hs⟩
    exact ⟨hc,(CubeGeometry.Census.stock_iff _ hc).mp hs⟩
  · rintro ⟨hc,hs⟩
    exact ⟨hc,(CubeGeometry.Census.stock_iff _ hc).mpr hs⟩

set_option maxRecDepth 100000 in
noncomputable def validAssemblyEquiv :
    {T : Finset Brick // ValidAssembly T} ≃
    {P : CubeGeometry.Brick → Prop // CubeGeometry.GlobalCover P ∧ CubeGeometry.GlobalInventory P} :=
  piecePredicate.subtypeEquiv valid_equiv

set_option maxRecDepth 100000 in
theorem valid_card_eq :
    Nat.card {T : Finset Brick // ValidAssembly T} =
    Nat.card {P : CubeGeometry.Brick → Prop // CubeGeometry.GlobalCover P ∧ CubeGeometry.GlobalInventory P} :=
  Nat.card_congr validAssemblyEquiv

end OMA.S_mo_311875

theorem OMA.solution : type_of% @OMA.S_mo_311875.main :=
  OMA.S_mo_311875.valid_card_eq.trans PaintedCube.LocalConfigurations.geometric_count
