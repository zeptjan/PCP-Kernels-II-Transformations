import Consequences
namespace Stretch.Six
open J E V Pairs
variable {d : Plan}

def sectionList (d : Plan) (e : E) : (n : Nat) → n ≤ d.k e + 1 → List (V d)
 | 0,_ => []
 | n+1,h => m e n (by omega) :: sectionList d e n (by omega)

theorem sectionSpec (e : E) (n : Nat) (h : n ≤ d.k e + 1) :
    (sectionList d e n h).length = n ∧ (sectionList d e n h).Nodup ∧
    (∀ s, j s ∉ sectionList d e n h) ∧
    (∀ f i hi, m f i hi ∈ sectionList d e n h ↔ f = e ∧ i < n) := by
  induction n with
  | zero => simp [sectionList]
  | succ n ih =>
    obtain ⟨len,nd,miss,mem⟩ := ih (by omega)
    simp only [sectionList,List.length_cons,len,List.nodup_cons,List.mem_cons,V.m.injEq]
    refine ⟨trivial,⟨by rw [mem]; simp,nd⟩,?_,?_⟩
    · intro s; simp [miss]
    · intro f i hi
      rw [mem]
      grind

def row (d : Plan) (e : E) := sectionList d e (d.k e+1) (by omega)
def listAll (d : Plan) : Listing (V d) := by
  let xs := row d p ++ row d q ++ row d r ++ row d t ++ row d u ++ row d w
  have prop (e : E) := sectionSpec (d := d) e (d.k e+1) (by omega)
  have miss (s : J) (e : E) : j s ∉ row d e := (prop e).2.2.1 s
  have mem (e f : E) (i) (hi : i ≤ d.k f) : m f i hi ∈ row d e ↔ f = e := by
    rw [row,(prop e).2.2.2]
    constructor
    · exact And.left
    · rintro rfl; exact ⟨rfl,by omega⟩
  have dis (e : E) (l : List (V d)) (nd : l.Nodup)
      (off : ∀ i hi, m e i hi ∉ l) : (l ++ row d e).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd,(prop e).2.1,?_⟩
    rintro x hx _ hy rfl
    cases x with
    | j s => exact miss s e hy
    | m f i hi =>
      have eq := (mem _ _ _ _).mp hy
      subst f; exact off i hi hx
  refine ⟨j a :: j b :: j c :: xs,?_,?_⟩
  · simp only [xs,List.nodup_cons,List.mem_cons,List.mem_append,miss]
    have ok : xs.Nodup := by
      unfold xs
      repeat' first | apply dis | exact (prop p).2.1 | simp [mem]
    simpa [xs,miss] using ok
  · intro x
    cases x with
    | j s => cases s <;> simp
    | m e i hi => cases e <;> simp [xs,mem]

theorem order (h : Nat) (hl : 4 ≤ h) :
    (listAll (family h hl)).items.length = 6*h - 7 := by
  have len (d : Plan) (e : E) : (row d e).length = d.k e+1 := (sectionSpec _ _ _).1
  simp only [listAll,List.length_cons,List.length_append,len]
  simp [family,offset]
  omega

theorem unique (d : Plan) : UniqueColour (Arc6 d) := by
  intro x y c₁ c₂ e g
  generalize hx : x = s at g
  generalize hy : y = t₁ at g
  cases e <;> cases g <;> simp_all

theorem oriented (h : Nat) (hl : 4 ≤ h) {x y col col'}
    (edge : Arc6 (family h hl) x y col) : ¬ Arc6 (family h hl) y x col' := by
  intro back
  have ne : x ≠ y := by rintro rfl; exact noLoop _ _ _ edge
  have cyc : Circuit (Arc6 (family h hl)) x 2 :=
    ⟨[x,y],_,.step edge trivial (.step back trivial .nil),by simp [ne],rfl,by decide⟩
  have := uniform h hl x cyc
  omega
end Stretch.Six
