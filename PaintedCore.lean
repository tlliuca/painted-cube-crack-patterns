import Mathlib.Data.Nat.Bitwise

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

/-- The stored directional weights come from exactly those octants with the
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
