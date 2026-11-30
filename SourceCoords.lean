import CubeBase

/-!
# Reassembling a painted cube

Allen O'Hara asked how many different crack patterns arise when 36 painted
1 × 2 × 3 bricks are reassembled to form a red 6 × 6 × 6 cube. This formalization
counts rotations of the whole cube separately, as the author permits. Bricks
with the same painted type are interchangeable.
Source: https://mathoverflow.net/questions/311875
Credit: @tlliuca, with OpenAI Codex (gpt-6.2-astra).

Every original brick has one painted 1 × 2 end. The painted area equals the
exterior area, so every painted face must remain on the exterior. Each visible
1 × 2 rectangle determines a whole brick by extending three units inward.
Rectangles sharing a nonzero edge segment on an outside face have parallel
edge axes. The connected tiling of each square face fixes those axes throughout
that face. A generic axis-parallel line through the cube then meets successive
brick faces at integer distances. These observations give the integral unlabelled
placement model below.

The original stack has 8 bricks painted only on their end, 16 with an additional
1 × 3 face, 4 with an additional 2 × 3 face, and four of each of the two
corner types. The corner types distinguish proper rotations from reflections.
-/

namespace OMA.S_mo_311875

abbrev Cell := Fin 6 × Fin 6 × Fin 6
abbrev Axis := Fin 3
abbrev Brick := Fin 6 × Fin 2 × Fin 5 × Fin 6

def coord (c : Cell) (d : Axis) : Nat :=
  match d.val with | 0 => c.1.val | 1 => c.2.1.val | _ => c.2.2.val

def axes (q : Fin 6) : Axis × Axis × Axis :=
  match q.val with
  | 0 => (0,1,2) | 1 => (0,2,1) | 2 => (1,2,0)
  | 3 => (1,0,2) | 4 => (2,0,1) | _ => (2,1,0)

/-- A brick specifies its ordered long, medium and short axes, the side of its
painted end, its start along the medium axis and its coordinate on the short axis. -/
def containsCell (p : Brick) (c : Cell) : Prop :=
  let (l,m,s) := axes p.1
  let start := 3*p.2.1.val
  start ≤ coord c l ∧ coord c l < start+3 ∧ p.2.2.1.val ≤ coord c m ∧
    coord c m < p.2.2.1.val+2 ∧ coord c s = p.2.2.2.val

/-- The codes represent end only, an extra medium-axis face, an extra short-axis
face, and the two possible handed corner frames. -/
def paintType (p : Brick) : Fin 5 :=
  let (l,m,_) := axes p.1
  let j := p.2.2.1.val
  let k := p.2.2.2.val
  let medium := j == 0 || j == 4
  let short := k == 0 || k == 5
  let highOdd := (p.2.1.val + (if j == 4 then 1 else 0) + (if k == 5 then 1 else 0)) % 2 == 1
  if medium then
    if short then (if highOdd != (m.val == (l.val+1)%3) then 3 else 4) else 1
  else if short then 2 else 0

def originalStock (c : Fin 5) : Nat :=
  match c.val with | 0 => 8 | 1 => 16 | _ => 4

def ValidAssembly (t : Finset Brick) : Prop :=
  (∀ c : Cell, ∃! p : Brick, p ∈ t ∧ containsCell p c) ∧
  (∀ h : Fin 5, (t.filter (fun p => paintType p = h)).card = originalStock h)

end OMA.S_mo_311875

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
