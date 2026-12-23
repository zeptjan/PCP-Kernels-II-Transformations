import Seed
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum Stretch.Obstruction Label J E V
variable {X : Type} {G H : Graph X} {v : X} {b n h : Nat}
def Edit (G H : Graph X) := ∃ s t,
  (∀ x y k, (x,y) ≠ (s,t) → (H x y k ↔ G x y k)) ∧
  (∀ k, G s t k ↔ k = 2) ∧ (∀ k, H s t k ↔ k = 0)

theorem growOld {x y : X} {k} :
    Grow G v b n (inl x) (inl y) k ↔ G x y k := by
  exact ⟨fun e => by cases e with | old f => exact f, Grow.old⟩

theorem growOther {x y : Pt X n} {k}
    (off : ∀ a d, x = inl a → y = inl d → False)
    (e : Grow G v b n x y k) : Grow H v b n x y k := by
  cases e with
  | old => exact False.elim (off _ _ rfl rfl)
  | start => exact .start
  | next i hi => exact .next i hi
  | back => exact .back

theorem keepEdit (e : Edit G H) : Edit (Grow G v b n) (Grow H v b n) := by
  obtain ⟨s,t,off,old,new⟩ := e
  refine ⟨inl s,inl t,?_,fun k => growOld.trans (old k),fun k => growOld.trans (new k)⟩
  intro x y k ne
  cases x <;> cases y
  · exact growOld.trans ((off _ _ k (by rintro eq; simp at eq; simp [eq.1,eq.2] at ne)).trans growOld.symm)
  all_goals exact ⟨growOther (by simp),growOther (by simp)⟩

def Locality (G H : Graph X) (h : Nat) :=
  (∀ x y, Reach G PC x y → Reach H PC x y) ∧
  ∃ S T : List X, S.Nodup ∧ T.Nodup ∧ S.length = 2*h-3 ∧ T.length = h-1 ∧
  ∀ x y, (Reach H PC x y ∧ ¬Reach G PC x y) ↔ x ∈ S ∧ y ∈ T

theorem keepLocal (hn : 2 ≤ n) (a : Port G v b) (d : Port H v b) (e : Locality G H h) :
    Locality (Grow G v b n) (Grow H v b n) h := by
  obtain ⟨mono,S,T,ds,dt,ls,lt,rect⟩ := e
  unfold Locality
  rw [relation (Nat.le_trans (by decide : 1 ≤ 2) hn) a,relation (Nat.le_trans (by decide : 1 ≤ 2) hn) d]
  refine ⟨?_,S.map inl,T.map inl,map_unique ds _ (by simp),map_unique dt _ (by simp),
    by simpa,by simpa,?_⟩
  · intro x y
    cases x <;> cases y <;> first | exact mono _ _ | exact id
  · intro x y
    cases x <;> cases y <;> simp [Chain.extend,rect]

theorem startLocal (h : Nat) (hl : 4 ≤ h) :
    Locality (Arc6 (family h hl)) (changed _) h := by
  let d := family h hl
  have nd (e) : (row d e).Nodup := (sectionSpec _ _ _).2.1
  have len (e) : (row d e).length = h-offset e+1 := (sectionSpec _ _ _).1
  refine ⟨fun _ _ => increased,row d q ++ row d u,row d r,
    List.nodup_append.mpr ⟨nd q,nd u,?_⟩,nd r,?_,?_,?_⟩
  · rintro x hx _ hy rfl
    have tq := (rowTag q _).mp hx
    have tu := (rowTag u _).mp hy
    simp [tq,el] at tu
  · rw [List.length_append,len,len]; simp [offset]; omega
  · rw [len]; simp [offset]; omega
  · intro x y
    rw [rectangle,List.mem_append,rowTag,rowTag,rowTag]
    rfl

theorem sameArcs (e : Edit G H) (x y : X) : (∃ k, G x y k) ↔ ∃ k, H x y k := by
  obtain ⟨s,t,off,old,new⟩ := e
  by_cases eq : (x,y) = (s,t)
  · cases Prod.mk.inj eq with
    | intro e f => subst x y; exact ⟨fun _ => ⟨0,(new _).mpr rfl⟩,fun _ => ⟨2,(old _).mpr rfl⟩⟩
  simp only [off _ _ _ eq]

theorem sameAdj (e : Edit G H) : Adj G = Adj H := by
  funext x y
  simp only [Adj,sameArcs e]

theorem editedUnique (e : Edit G H) (u : UniqueColour G) : UniqueColour H := by
  obtain ⟨s,t,off,_,new⟩ := e
  intro x y a d p q
  by_cases eq : (x,y) = (s,t)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ((new a).mp p).trans ((new d).mp q).symm
  exact u _ _ _ _ ((off x y a eq).mp p) ((off x y d eq).mp q)

theorem recode (same : ∀ x y, (∃ k, G x y k) ↔ ∃ k, H x y k)
    {x y l p q} (run : Run G AnyTurn p x l y q) (p' : Option Nat) :
    ∃ q', Run H AnyTurn p' x l y q' := by
  induction run generalizing p' with
  | nil => exact ⟨_,.nil⟩
  | step e _ _ ih =>
    obtain ⟨k,f⟩ := (same _ _).mp ⟨_,e⟩
    obtain ⟨_,r⟩ := ih (some k)
    exact ⟨_,.step f (by cases p' <;> trivial) r⟩
end Amp
