import Recolour
namespace Stretch.Six
open J E V Obstruction Label
variable {d : Plan} {x y z : V d} {h : Nat} {hl : 4 ≤ h}

-- Before the first edited edge, the old path was legal.
theorem untilEdit {l pc out} (run : Run (changed d) PC pc x l z out)
    (nd : (l ++ [z]).Nodup) :
    ∃ ys o v, Run (Arc6 d) PC pc x ys v o ∧ (ys ++ [v]).Sublist (l ++ [z]) ∧
      (v = z ∨ v = pivot d) := by
  induction run with
  | nil => exact ⟨_,_,_,.nil,List.Sublist.refl _,.inl rfl⟩
  | @step x y col pc l z o edge ok tail ih =>
    rcases edge with ⟨_,e⟩ | ⟨eq,_,_⟩
    · obtain ⟨_,_,_,r',sub,alt⟩ := ih (List.nodup_cons.mp nd).2
      exact ⟨_,_,_,.step e ok r',sub.cons₂ _,alt⟩
    · exact ⟨_,_,_,.nil,(List.nil_sublist _).cons₂ x,.inr eq⟩

theorem oldOrPivot (np : x ≠ pivot d) (path : Reach (changed d) PC x z) :
    Reach (Arc6 d) PC x z ∨ Reach (Arc6 d) PC x (pivot d) := by
  obtain ⟨_,_,run,n,nd⟩ := path
  have off : x ≠ z := by
    intro eq; subst z; exact Fibre.irreflexive ⟨_,_,run,n,nd⟩
  obtain ⟨ys,o,v,r',sub,alt⟩ := untilEdit run nd
  have ne : ys ≠ [] := by
    intro e; subst ys; cases r'; rcases alt with eq|eq
    · exact off eq
    · exact np eq
  have leg : Reach (Arc6 d) PC x v := ⟨_,_,r',ne,nd.sublist sub⟩
  rcases alt with rfl|rfl
  · exact .inl leg
  · exact .inr leg

def selected (d : Plan) (x : V d) := x = endOf d p ∨ x = endOf d r

theorem independent (d : Plan) (x y) (a' : selected d x) (b' : selected d y) :
    ¬ Reach (changed d) PC x y := by
  intro k
  rcases a' with rfl|rfl <;> rcases b' with rfl|rfl
  · exact Fibre.irreflexive k
  · rcases oldOrPivot (by simp [pivot,endOf]) k with f|f <;>
      have := bound f <;> simp [bounds,tag,el,endOf,pivot] at this
  · rcases oldOrPivot (by simp [pivot,endOf]) k with f|f <;>
      have := bound f <;> simp [bounds,tag,el,endOf,pivot] at this
  · exact Fibre.irreflexive k

theorem arrive {col} (e : changed d x (j c) col) : col ≠ 2 := by
  rcases e with ⟨ne,edge⟩|⟨_,_,rfl⟩
  · generalize eq : (j c : V d) = y at edge
    cases edge with
    | finish f => cases f <;> first | decide | exact (ne rfl).elim | simp [dst] at eq
    | _ => simp at eq
  · decide

theorem endSafe {l pc o} (r' : Run (changed d) PC pc x l z o)
    (init : x = j c → OK PC pc 2) : z = j c → OK PC o 2 := by
  induction r' with
  | nil => exact init
  | step edge _ _ ih =>
    apply ih
    rintro rfl
    exact arrive edge

theorem ontoAnyR {x : V (family h hl)} {f l k}
    (i : Nat) (hi : i ≤ (family h hl).k r) (leg : Leg x (j c) f k l) (safe : R ∉ l) :
    Reach (changed _) PC x (m r i hi) := by
  obtain ⟨xs,rx,_,nx,sx⟩ := leg none trivial
  obtain ⟨o,run,_⟩ := forward rx (.inl rfl) (.inl rfl)
  have ok := endSafe run (by intro; trivial) rfl
  obtain ⟨_,head'⟩ := headLeg r i hi
  obtain ⟨ys,ry,ney,ny,sy⟩ := head' o ok
  have keep {s t : V (family h hl)} {l' pc out} (rt : Run (Arc6 _) PC pc s l' t out)
      (avoid : pivot _ ∉ l') : Run (changed _) PC pc s l' t out := by
    induction rt with
    | nil => exact .nil
    | step e fit _ ih =>
      exact .step (.inl ⟨by rintro rfl; exact avoid List.mem_cons_self,e⟩) fit
        (ih (fun m' => avoid (List.mem_cons_of_mem _ m')))
  have avoid : pivot _ ∉ ys := by
    intro hit
    have := sy _ hit
    simp [tag,pivot,endOf,el,jl,src] at this
  have join {s v t : V (family h hl)} {as bs pc k' out}
      (a' : Run (changed _) PC pc s as v k') (b' : Run (changed _) PC k' v bs t out) :
      Run (changed _) PC pc s (as ++ bs) t out := by
    induction a' with
    | nil => exact b'
    | step e fit _ ih => exact .step e fit (ih b')
  refine ⟨_,_,join run (keep ry avoid),by simp [ney],?_⟩
  rw [List.append_assoc]
  apply List.nodup_append.mpr
  refine ⟨(simple_end.mp nx).1,ny,?_⟩
  rintro v mx _ my rfl
  have labels : tag v ∈ [C,R] := by
    rcases List.mem_append.mp my with e|e
    · exact sy v e
    · simp at e; simp [e,tag,el]
  rcases List.mem_cons.mp labels with a'|b'
  · exact (simple_end.mp nx).2 ((tagJ v c a') ▸ mx)
  · exact safe ((List.mem_singleton.mp b') ▸ sx v mx)

theorem ontoR {x : V (family h hl)} {f l k}
    (leg : Leg x (j c) f k l) (safe : R ∉ l) :
    Reach (changed _) PC x (endOf _ r) := by
  exact ontoAnyR 0 (Nat.zero_le _) leg safe

theorem internal {e i} {hi : i ≤ d.k e} (ne : i ≠ 0) :
    Reach (Arc6 d) PC (m e i hi) (endOf d e) := by
  obtain ⟨xs,out,run,nd,_,_,_⟩ := through (d := d) e (i := i+1) (n := 1)
    (by omega) (by omega) none (by intros; trivial)
  refine ⟨xs,out,run,?_,nd⟩
  intro eq
  subst xs
  simp only [pos] at run
  cases run
  contradiction

theorem restored (h) (hl : 4 ≤ h) :
    Kernel (changed (family h hl)) PC (selected _) := by
  let d := family h hl
  refine ⟨independent _,?_⟩
  intro x miss
  have W' := fullLeg d w (by decide)
  have U' := fullLeg d u (by decide)
  have aim : selected d (endOf d r) := .inr rfl
  cases x with
  | j s =>
    cases s
    · exact ⟨_,aim,ontoR W' (by decide)⟩
    · exact ⟨_,aim,ontoR U' (by decide)⟩
    · obtain ⟨_,leg⟩ := headLeg r 0 (Nat.zero_le (d.k r))
      exact ⟨_,aim,increased leg.path⟩
  | m e i hi =>
    have L := suffixLeg e i hi
    cases e
    · exact ⟨_,.inl rfl,increased (internal (by rintro rfl; exact miss (.inl rfl)))⟩
    · exact ⟨_,aim,ontoR (L.add U' (by decide) (by simp only [tag]; decide)) (by decide)⟩
    · exact ⟨_,aim,increased (internal (by rintro rfl; exact miss (.inr rfl)))⟩
    · exact ⟨_,aim,ontoR ((L.add ba (by decide) (by simp only [tag]; decide)).add W'
        (by decide) (by simp only [tag]; decide)) (by decide)⟩
    · exact ⟨_,aim,ontoR L (by decide)⟩
    · exact ⟨_,aim,ontoR L (by decide)⟩

theorem switch (h) (hl : 4 ≤ h) :
    let d := family h hl
    Good (Arc6 d) PC ∧ Good (changed d) PC ∧ Palette (changed d) 3 ∧
    (¬ ∃ K, Kernel (Arc6 d) PC K) ∧ Kernel (changed d) PC (selected d) ∧
    (∀ x y, Reach (Arc6 d) PC x y → Reach (changed d) PC x y) ∧
    (∀ x y, (∃ k, Arc6 d x y k) ↔ ∃ k, changed d x y k) ∧
    (∀ x y k, (x,y) ≠ (pivot d,j c) → (changed d x y k ↔ Arc6 d x y k)) ∧
    (∀ k, Arc6 d (pivot d) (j c) k ↔ k = 2) ∧
    (∀ k, changed d (pivot d) (j c) k ↔ k = 0) :=
  ⟨proper h hl,(changedGood h hl).1,(changedGood h hl).2,noKernel _,restored h hl,
    fun _ _ => increased,oneArc _⟩
end Stretch.Six
