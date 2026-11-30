import PaintedCore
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


#print axioms domino_lookup
end PaintedCube