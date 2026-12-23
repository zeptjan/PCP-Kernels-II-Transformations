import Detour
namespace Stretch.Six
open J E V
variable {d : Plan} {x y z : V d} {h : Nat} {hl : 4 ≤ h}

def endOf (d : Plan) (e : E) : V d := m e 0 (Nat.zero_le _)
def pivot (d : Plan) := endOf d u
def changed (d : Plan) : Graph (V d) := fun x y col =>
  (x ≠ pivot d ∧ Arc6 d x y col) ∨ (x = pivot d ∧ y = j c ∧ col = 0)

theorem pivotArc {col} (e : Arc6 d (pivot d) y col) : y = j c ∧ col = 2 := by
  cases e; exact ⟨rfl,rfl⟩

theorem oneArc (d : Plan) :
    (∀ x y, (∃ k, Arc6 d x y k) ↔ ∃ k, changed d x y k) ∧
    (∀ x y k, (x,y) ≠ (pivot d,j c) → (changed d x y k ↔ Arc6 d x y k)) ∧
    (∀ k, Arc6 d (pivot d) (j c) k ↔ k = 2) ∧
    (∀ k, changed d (pivot d) (j c) k ↔ k = 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨k,e⟩
      by_cases eq : x = pivot d
      · subst x; exact ⟨0,.inr ⟨rfl,(pivotArc e).1,rfl⟩⟩
      exact ⟨_,.inl ⟨eq,e⟩⟩
    · rintro ⟨k,⟨_,e⟩|⟨rfl,rfl,_⟩⟩
      · exact ⟨_,e⟩
      · exact ⟨_,.finish u⟩
  · intro x y k off
    constructor
    · rintro (⟨_,e⟩|⟨rfl,rfl,_⟩)
      · exact e
      · contradiction
    · intro e
      exact .inl ⟨by rintro rfl; exact off (by rw [(pivotArc e).1]),e⟩
  · intro k; exact ⟨fun e => (pivotArc e).2,by rintro rfl; exact .finish u⟩
  · simp [changed]

def Matches (v : V d) (old new : Option Nat) :=
  old = new ∨ (v = j c ∧ old = some 2 ∧ new = some 0)

theorem pivotIncoming {x : V (family h hl)} {col}
    (edge : Arc6 _ x (pivot _) col) : col = 1 := by
  generalize eq : pivot (family h hl) = v at edge
  cases edge with
  | beginC e =>
    simp [pivot,endOf] at eq
    obtain ⟨rfl,sz⟩ := eq
    simp [family,offset] at sz
    omega
  | next e i hi =>
    simp [pivot,endOf] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  | _ => contradiction

theorem exitC {col} (edge : Arc6 d (j c) y col) : col ≠ 0 := by
  generalize eq : (j c : V d) = x at edge
  cases edge with
  | beginC e => cases e <;> simp [src] at eq <;> decide
  | cb | ba => decide
  | _ => contradiction

def Arrived (v : V d) (o : Option Nat) :=
  o = none ∨ ∃ s col, Arc6 d s v col ∧ o = some col

theorem turn {x y : V (family h hl)} {old new col col'}
    (match' : Matches x old new) (prev : Arrived x old)
    (e : Arc6 _ x y col) (f : changed _ x y col') (ok : OK PC old col) :
    OK PC new col' := by
  rcases f with ⟨ne,e'⟩|⟨rfl,rfl,rfl⟩
  · have same := unique _ _ _ _ _ e e'
    subst col'
    rcases match' with rfl|⟨rfl,rfl,rfl⟩
    · exact ok
    · exact Ne.symm (exitC e)
  · rcases match' with rfl|⟨bad,_,_⟩
    · rcases prev with rfl|⟨v,k,a',rfl⟩
      · trivial
      · rw [pivotIncoming a']; exact (show (1:Nat) ≠ 0 by decide)
    · contradiction

theorem forward {x z : V (family h hl)} {l old out}
    (run : Run (Arc6 _) PC old x l z out) {new}
    (prev : Arrived x old) (match' : Matches x old new) :
    ∃ out', Run (changed _) PC new x l z out' ∧ Matches z out out' := by
  induction run generalizing new with
  | nil => exact ⟨_,.nil,match'⟩
  | @step x y k pc l z o e ok _ ih =>
    have step : ∃ k', changed _ x y k' ∧ Matches y (some k) (some k') := by
      by_cases eq : x = pivot _
      · subst x
        obtain ⟨rfl,rfl⟩ := pivotArc e
        exact ⟨0,.inr ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl,rfl⟩⟩
      exact ⟨k,.inl ⟨eq,e⟩,.inl rfl⟩
    obtain ⟨k',f,m'⟩ := step
    obtain ⟨o',t',m''⟩ := ih (.inr ⟨_,_,e,rfl⟩) m'
    exact ⟨_,.step f (turn match' prev e f ok) t',m''⟩

theorem increased {x z : V (family h hl)} (path : Reach (Arc6 _) PC x z) :
    Reach (changed _) PC x z := by
  obtain ⟨_,_,run,ne,nd⟩ := path
  obtain ⟨_,r',_⟩ := forward run (.inl rfl) (.inl rfl)
  exact ⟨_,_,r',ne,nd⟩

theorem backwardEdge {k} (f : changed d x y k) :
    ∃ b, Arc6 d x y b ∧ Matches y (some b) (some k) := by
  rcases f with ⟨_,e⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨_,e,.inl rfl⟩
  exact ⟨_,.finish u,.inr ⟨rfl,rfl,rfl⟩⟩

theorem backwards {l pc out} (run : Run (changed d) AnyTurn pc x l z out)
    {old} (prev : Arrived x old) (m' : Matches x old pc) :
    ∃ o, Run (Arc6 d) AnyTurn old x l z o ∧ Arrived z o ∧ Matches z o out := by
  induction run generalizing old with
  | nil => exact ⟨_,.nil,prev,m'⟩
  | step e _ _ ih =>
    obtain ⟨_,f,m⟩ := backwardEdge e
    obtain ⟨_,run,a',b'⟩ := ih (.inr ⟨_,_,f,rfl⟩) m
    exact ⟨_,.step f (by cases old <;> trivial) run,a',b'⟩

theorem changedGood (h) (hl : 4 ≤ h) :
    Good (changed (family h hl)) PC ∧ Palette (changed (family h hl)) 3 := by
  constructor
  · intro x y k l o e run nd
    obtain ⟨_,old,fit⟩ := backwardEdge e
    obtain ⟨_,t',a',m'⟩ := backwards run (.inr ⟨_,_,old,rfl⟩) fit
    exact turn m' a' old e (proper h hl _ _ _ _ _ old t' nd)
  · rintro _ _ _ (⟨_,e⟩|⟨_,_,rfl⟩)
    · exact Nat.lt_succ_of_le (palette e)
    · decide
end Stretch.Six
