import Mathlib.SetTheory.Cardinal.Finite
import IndexCore
import Mathlib.Tactic.FinCases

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
