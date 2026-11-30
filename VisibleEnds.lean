import SourceCoords
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_mo_311875

/-- An end rectangle records its supporting cube face and the lower and upper
corners of its axis-parallel bounding box in global geometric coordinates. -/
structure EndRectangle where
  normal : Axis
  side : Fin 2
  lower : Axis → ℕ
  upper : Axis → ℕ
deriving DecidableEq

/-- The visible 1 × 2 end on the boundary of a 1 × 2 × 3 brick. -/
def endRectangle (p : Brick) : EndRectangle :=
  let (l,m,_) := axes p.1
  let lo := fun d => if d=l then 6*p.2.1.val else if d=m then p.2.2.1.val else p.2.2.2.val
  ⟨l,p.2.1,lo,fun d => lo d + (if d=l then 0 else if d=m then 2 else 1)⟩

private def recoverEnd (r : EndRectangle) : Brick :=
  let l := r.normal
  let m : Axis := if r.upper 0=r.lower 0+2 then 0 else if r.upper 1=r.lower 1+2 then 1 else 2
  let s : Axis := Fin.ofNat 3 (3-l.val-m.val)
  let o : Fin 6 :=
    match l.val,m.val with
    | 0,1 => 0 | 0,_ => 1 | 1,2 => 2 | 1,_ => 3 | 2,0 => 4 | _,_ => 5
  (o,r.side,Fin.ofNat 5 (r.lower m),Fin.ofNat 6 (r.lower s))

private theorem recover_end : ∀ p : Brick, recoverEnd (endRectangle p) = p := by
  simp only [Prod.forall]
  decide +kernel

theorem endRectangle_injective : Function.Injective endRectangle :=
  Function.LeftInverse.injective recover_end

def endPattern (t : Finset Brick) : Finset EndRectangle := t.map ⟨_,endRectangle_injective⟩

theorem endPattern_injective : Function.Injective endPattern := by
  intro t u h
  exact Finset.map_injective _ h

/-- Fixed-frame visible end rectangles attainable using the original stock. -/
def realisableEndPatterns : Set (Finset EndRectangle) :=
  Set.range fun t : {t : Finset Brick // ValidAssembly t} => endPattern t.val

noncomputable def endPatternEquiv :
    {t : Finset Brick // ValidAssembly t} ≃ realisableEndPatterns :=
  Equiv.ofInjective _ (endPattern_injective.comp Subtype.val_injective)

#print axioms endPatternEquiv
end OMA.S_mo_311875
