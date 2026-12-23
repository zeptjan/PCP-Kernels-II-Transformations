import Size
namespace Stretch.Six
open J E V Pairs
variable {d : Plan}

def startPair (d : Plan) (e : E) : V d × V d :=
  (j (src e), m e (d.k e) (Nat.le_refl _))
def nextV : V d → V d
  | j a => (startPair d p).2
  | j b => j a
  | j c => j b
  | m e 0 _ => j (dst e)
  | m e (i+1) hi => m e i (by omega)

def extras (d : Plan) := [startPair d q,startPair d r,startPair d t,startPair d u,startPair d w]
def edgeList (d : Plan) := extras d ++ (listAll d).items.map (fun x => (x,nextV x))

theorem extras_mem {z : V d × V d} : z ∈ extras d ↔ ∃ e, e ≠ p ∧ z = startPair d e := by
  simp only [extras,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨q,by decide,rfl⟩
    · exact ⟨r,by decide,rfl⟩
    · exact ⟨t,by decide,rfl⟩
    · exact ⟨u,by decide,rfl⟩
    · exact ⟨w,by decide,rfl⟩
  · rintro ⟨e,ne,rfl⟩
    cases e <;> simp_all

theorem edges_unique (d : Plan) : (edgeList d).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨by simp [extras,startPair],map_unique (listAll d).unique _ ?_,?_⟩
  · intro x _ y _ hx; exact congrArg Prod.fst hx
  · intro z hz z' hz' eq
    obtain ⟨e,ne,rfl⟩ := extras_mem.mp hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz'
    have fst := congrArg Prod.fst eq
    change j (src e) = x at fst
    subst x
    cases e <;> simp [startPair,src,nextV] at eq ne

theorem edges_mem (x y : V d) : (x,y) ∈ edgeList d ↔ ∃ col, Arc6 d x y col := by
  rw [edgeList,List.mem_append,extras_mem,List.mem_map]
  constructor
  · rintro (⟨e,_,eq⟩|⟨v,_,eq⟩)
    · simp only [startPair,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,.beginC e⟩
    · cases eq
      cases x with
      | j s =>
        cases s
        · exact ⟨_,.beginC p⟩
        · exact ⟨_,.ba⟩
        · exact ⟨_,.cb⟩
      | m e i hi =>
        cases i with
        | zero => exact ⟨_,.finish e⟩
        | succ n => exact ⟨_,.next e n hi⟩
  · rintro ⟨_,edge⟩
    cases edge with
    | beginC e =>
      by_cases hp : e = p
      · subst e; exact .inr ⟨_,(listAll d).full (j a),rfl⟩
      exact .inl ⟨e,hp,rfl⟩
    | _ => exact .inr ⟨_,(listAll d).full _,rfl⟩

theorem arcCount (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    (edgeList d).Nodup ∧ (∀ x y, (x,y) ∈ edgeList d ↔ ∃ col, Arc6 d x y col) ∧
      (edgeList d).length = 6*h-2 := by
  refine ⟨edges_unique _,edges_mem,?_⟩
  rw [edgeList,List.length_append,List.length_map,order]
  simp [extras]
  omega
end Stretch.Six
