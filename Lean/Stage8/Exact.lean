import Petals
namespace Stretch.Six
open J E V Obstruction Label Pairs
variable {d : Plan} {h : Nat} {hl : 4 ≤ h}

def pair (x y : V d) := fun z => z = x ∨ z = y

theorem eachPair {x y : V (family h hl)} (xp : tag x = P) (yr : tag y = R) :
    Kernel (changed _) PC (pair x y) := by
  constructor
  · rintro _ _ (rfl|rfl) (rfl|rfl) path
    · exact Fibre.irreflexive path
    · have bnd := unchangedBound (e := p) (.inl rfl) xp path
      simp [bounds,yr] at bnd
    · have bnd := unchangedBound (e := r) (.inr rfl) yr path
      simp [bounds,xp] at bnd
    · exact Fibre.irreflexive path
  · intro v miss
    by_cases vp : tag v = P
    · exact ⟨x,.inl rfl,internalPetal (e := p) (.inl rfl) vp xp (fun e => miss (.inl e))⟩
    exact ⟨y,.inr rfl,reachR yr vp (fun e => miss (.inr e))⟩

theorem classify (K : V (family h hl) → Prop) :
    Kernel (changed _) PC K ↔ ∃ x y, tag x = P ∧ tag y = R ∧ pair x y = K := by
  constructor
  · intro k
    let d := family h hl
    have noC : ¬ K (j c) := by
      intro kc
      have exclude (v) (bnd : bounds p (tag v)) : ¬ K v := by
        intro kv
        rcases conflictsC v bnd with path|path
        · exact k.independent _ _ kc kv path
        · exact k.independent _ _ kv kc path
      obtain ⟨v,kv,path⟩ := k.absorbs (endOf d p) (exclude _ (.inl rfl))
      exact exclude v (unchangedBound (e := p) (.inl rfl) rfl path) kv
    have hasR : ∃ y, K y ∧ tag y = R := by
      by_cases present : K (endOf d r)
      · exact ⟨_,present,rfl⟩
      obtain ⟨y,ky,path⟩ := k.absorbs _ present
      rcases unchangedBound (e := r) (.inr rfl) rfl path with yr|yc
      · exact ⟨_,ky,yr⟩
      · exact False.elim (noC ((tagJ y c yc) ▸ ky))
    obtain ⟨y,ky,yr⟩ := hasR
    have rest (z) (kz : K z) (ne : z ≠ y) : tag z = P :=
      Classical.byContradiction (fun np => k.independent z y kz ky (reachR yr np ne))
    have hasP : ∃ x, K x ∧ tag x = P := by
      by_cases present : K (endOf d p)
      · exact ⟨_,present,rfl⟩
      obtain ⟨x,kx,path⟩ := k.absorbs _ present
      have ne : x ≠ y := by
        rintro rfl
        have bnd := unchangedBound (e := p) (.inl rfl) rfl path
        simp [bounds,yr] at bnd
      exact ⟨_,kx,rest x kx ne⟩
    obtain ⟨x,kx,xp⟩ := hasP
    refine ⟨x,y,xp,yr,?_⟩
    funext z
    apply propext
    constructor
    · rintro (rfl|rfl) <;> assumption
    · intro kz
      by_cases eq : z = y
      · exact .inr eq
      exact .inl (Classical.byContradiction fun ne => k.independent z x kz kx
        (internalPetal (e := p) (.inl rfl) (rest z kz eq) xp ne))
  · rintro ⟨x,y,xp,yr,rfl⟩
    exact eachPair xp yr

theorem rowTag (e : E) (x : V d) : x ∈ row d e ↔ tag x = el e := by
  have spec := sectionSpec (d := d) e (d.k e+1) (Nat.le_refl _)
  constructor
  · intro hx
    cases x with
    | j s => exact False.elim (spec.2.2.1 s hx)
    | m f i hi =>
      obtain ⟨rfl,_⟩ := (spec.2.2.2 f i hi).mp hx
      rfl
  · intro eq
    obtain ⟨i,hi,rfl⟩ := tagM x e eq
    exact (spec.2.2.2 _ _ _).mpr ⟨rfl,by omega⟩

def menuR (x : V d) := (row d r).map (pair x)

theorem leftUnique {x y z t : V d} (xp : tag x = P) (tr : tag t = R)
    (eq : pair x y = pair z t) : x = z := by
  have m' : pair z t x := (congrFun eq x).mp (.inl rfl)
  rcases m' with same|rfl
  · exact same
  · simp [xp] at tr

theorem uniqueChoices (xs : List (V d)) (nd : xs.Nodup)
    (sel : ∀ x ∈ xs, tag x = P) : (xs.flatMap menuR).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have xp := sel _ List.mem_cons_self
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih rest (fun z hz => sel _ (List.mem_cons_of_mem x hz)),?_⟩
    · apply map_unique (sectionSpec r (d.k r+1) (Nat.le_refl _)).2.1
      intro y hy z _ eq
      have yr : tag y = R := (rowTag r y).mp hy
      have m' : pair x z y := (congrFun eq y).mp (.inr rfl)
      rcases m' with rfl|yz
      · simp [yr] at xp
      · exact yz
    · rintro K hk _ hj rfl
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hk
      obtain ⟨z,hz,hj⟩ := List.mem_flatMap.mp hj
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp hj
      have xz := leftUnique xp ((rowTag r t).mp ht) eq.symm
      exact absent (xz.symm ▸ hz)

theorem lengthChoices (xs : List (V d)) :
    (xs.flatMap menuR).length = xs.length * (row d r).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [menuR,Nat.add_comm]

theorem exactChange (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    countK (listAll d) (Arc6 d) = 0 ∧ countK (listAll d) (changed d) = (h-1)^2 := by
  let d := family h hl
  let M := listAll d
  constructor
  · have emp : kernels M (Arc6 d) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro K hk
      exact noKernel d ⟨_,(kernels_mem M K).mp hk⟩
    exact congrArg List.length emp
  have nd := uniqueChoices (row d p) (sectionSpec p (d.k p+1) (Nat.le_refl _)).2.1
    (fun x hx => (rowTag p x).mp hx)
  have size := size_eq (kernels_unique M (changed d)) nd (by
    intro K
    rw [kernels_mem,classify,List.mem_flatMap]
    constructor
    · rintro ⟨x,y,xp,yr,rfl⟩
      exact ⟨x,(rowTag p x).mpr xp,List.mem_map.mpr ⟨y,(rowTag r y).mpr yr,rfl⟩⟩
    · rintro ⟨x,hx,hk⟩
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hk
      exact ⟨x,y,(rowTag p x).mp hx,(rowTag r y).mp hy,eq⟩)
  have len (e : E) : (row d e).length = h - offset e + 1 :=
    (sectionSpec (d := d) e (d.k e+1) (Nat.le_refl _)).1
  change (kernels M (changed d)).length = _
  rw [size,lengthChoices,len,len,Nat.pow_succ,Nat.pow_one]
  simp only [offset,show h-2+1 = h-1 by omega]
end Stretch.Six
