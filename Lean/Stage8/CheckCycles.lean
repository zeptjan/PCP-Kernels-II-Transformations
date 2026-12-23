import Family
namespace Stretch.Six
open Obstruction J E V
variable {d : Plan} {s goal : J} {F : List J} {x y : V d} {a₀ n h : Nat} {prev : Option Nat}

def Check (d : Plan) (h : Nat) (goal : J) (a₀ : Nat) (F : List J)
    (x : V d) (prev : Option Nat) (n : Nat) :=
  ∀ xs q', Run (Arc6 d) AnyTurn prev x xs (j goal) q' → xs.Nodup →
    (∀ v ∈ F, j v ∉ xs) → n + xs.length = h ∧ OK PC q' a₀

theorem reached (mem : s ∈ F) (eq : s = goal → n = h ∧ OK PC prev a₀) :
    Check d h goal a₀ F (j s) prev n := by
  intro xs out run _ no
  cases run with
  | nil => exact eq rfl
  | step => exact False.elim (no _ mem List.mem_cons_self)

theorem corridor (e : E) (i) (hi : i ≤ d.k e)
    (tail : Check d h goal a₀ F (j (dst e)) (some (last e)) (n + (i+1))) :
    Check d h goal a₀ F (m e i hi) prev n := by
  induction i generalizing n prev with
  | zero =>
    intro xs out run nd no
    cases run with
    | step edge _ r' =>
      cases edge
      have k := tail _ _ r' (List.nodup_cons.mp nd).2
        (fun v m' ht => no v m' (List.mem_cons_of_mem _ ht))
      simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using k
  | succ i ih =>
    intro xs out run nd no
    cases run with
    | step edge _ r' =>
      cases edge
      have k := ih (by omega) (n := n+1) (by rw [show n+1+(i+1)=n+(i+1+1) by omega]; exact tail)
        _ _ r' (List.nodup_cons.mp nd).2 (fun v m' ht => no v m' (List.mem_cons_of_mem _ ht))
      simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using k

theorem scan (notEnd : s ≠ goal)
    (cb : s = c → Check d h goal a₀ (s::F) (j b) (some 1) (n+1))
    (ba : s = b → Check d h goal a₀ (s::F) (j a) (some 2) (n+1))
    (next : ∀ e, s = src e → Check d h goal a₀ (s::F) (j (dst e)) (some (last e))
      (n+1+(d.k e+1))) :
    Check d h goal a₀ F (j s) prev n := by
  intro xs out run nd no
  cases run with
  | nil => contradiction
  | @step _ _ _ _ l _ _ edge _ tail =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    have free : ∀ v ∈ s::F, j v ∉ l := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|k
      · exact miss
      exact fun i => no v k (List.mem_cons_of_mem _ i)
    rw [List.length_cons,show n+(l.length+1)=n+1+l.length by omega]
    cases edge with
    | cb => exact cb rfl _ _ tail rest free
    | ba => exact ba rfl _ _ tail rest free
    | beginC e => exact corridor e _ (Nat.le_refl _) (next e rfl) _ _ tail rest free

theorem test (hl : 4 ≤ h) {col} {y : V (family h hl)}
    (edge : Arc6 (family h hl) (j s) y col) :
    Check (family h hl) h s col [s] y (some col) 1 := by
  cases edge
  all_goals try (apply corridor; rename_i e; cases e)
  all_goals
    repeat' first
      | (apply reached; decide; simp [family,offset,src,dst,first,last,PC,OK] <;> omega)
      | (apply scan; decide)
      | (intro e; cases e <;> simp [src] )
      | simp [dst]

theorem junctionCheck (hl : 4 ≤ h) {col ys out} {y : V (family h hl)}
    (edge : Arc6 (family h hl) (j s) y col)
    (tail : Run (Arc6 (family h hl)) AnyTurn (some col) y ys (j s) out)
    (nd : (j s :: ys).Nodup) : 1 + ys.length = h ∧ OK PC out col := by
  obtain ⟨off,nd'⟩ := List.nodup_cons.mp nd
  exact test hl edge _ _ tail nd' (by simpa using off)

theorem finalEdge {ys pc out}
    (run : Run (Arc6 d) AnyTurn pc x ys y out) (ne : x ≠ y) :
    ∃ v col, Arc6 d v y col ∧ out = some col := by
  induction run with
  | nil => contradiction
  | step edge _ tail ih =>
    cases tail with
    | nil => exact ⟨_,_,edge,rfl⟩
    | step edge' _ tail' =>
      clear ih ne edge
      have lastStep {x' y' : V d} {l' prev' out'}
          (e : Run (Arc6 d) AnyTurn prev' x' l' y' out') :
          prev' = out' ∧ l' = [] ∨ ∃ v col, Arc6 d v y' col ∧ out' = some col := by
        induction e with
        | nil => exact .inl ⟨rfl,rfl⟩
        | step a _ rest hi =>
          rcases hi with ⟨hq,hn⟩|i
          · subst_vars; cases rest; exact .inr ⟨_,_,a,rfl⟩
          · exact .inr i
      rcases lastStep tail' with ⟨hq,hn⟩|i
      · subst_vars; cases tail'; exact ⟨_,_,edge',rfl⟩
      · exact i

theorem proper (h) (hl : 4 ≤ h) : Good (Arc6 (family h hl)) PC := by
  intro x y col ys out edge run nd
  cases x with
  | j s => exact (junctionCheck hl edge run nd).2
  | m e i hi =>
    have off : y ≠ m e i hi := by
      intro eq
      subst y
      cases edge
    obtain ⟨v,c',lastEdge,rfl⟩ := finalEdge run off
    have ink : col = (family h hl).ink e i := by
      cases edge with
      | finish => exact ((family h hl).bottom _).symm
      | next => rfl
    rw [ink]
    cases lastEdge with
    | beginC => exact (family h hl).top e
    | next _ n he => exact (family h hl).turns e _ he

theorem uniform (h) (hl : 4 ≤ h) (x : V (family h hl)) {n}
    (cycle : Circuit (Arc6 (family h hl)) x n) : n = h := by
  have atJ (s) (cir : Circuit (Arc6 (family h hl)) (j s) n) : n = h := by
    obtain ⟨xs,_,r',nd,rfl,pos'⟩ := cir
    cases r' with
    | nil => simp at pos'
    | step edge _ run =>
      have eq := (junctionCheck hl edge run nd).1
      simpa [Nat.add_comm] using eq
  cases x with
  | j s => exact atJ s cycle
  | m e i hi =>
    induction i with
    | zero =>
      obtain ⟨_,_,edge,cir⟩ := rotate cycle
      cases edge
      exact atJ _ cir
    | succ i ih =>
      obtain ⟨_,_,edge,cir⟩ := rotate cycle
      cases edge
      exact ih _ cir
end Stretch.Six
