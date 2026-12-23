import Chains
namespace Stretch.Six
open Obstruction J E V Label
variable {d : Plan} {L : Label → Prop} {F : List J} {s : J} {col : Option Nat}
def Limit (L : Label → Prop) (F : List J) (x : V d) (col : Option Nat) :=
  ∀ ys z out, Run (Arc6 d) PC col x ys z out → (ys ++ [z]).Nodup →
  (∀ v ∈ F, j v ∉ ys ++ [z]) → L (tag z)

theorem blocked (h : s ∈ F) : Limit (d := d) L F (j s) col := by
  intro ys z out run _ no
  apply False.elim
  apply no s h
  cases run <;> simp

theorem inside (e : E) (i : Nat) (h : i ≤ d.k e) (yes : L (el e))
    (rest : Limit (d := d) L F (j (dst e)) (some (last e))) :
    Limit L F (m e i h) col := by
  induction i generalizing col with
  | zero =>
    intro ys z out run nd no
    cases run with
    | nil => exact yes
    | step edge _ tail =>
      cases edge
      exact rest _ _ _ tail (List.nodup_cons.mp nd).2
        (fun v mem k => no v mem (List.mem_cons_of_mem _ k))
  | succ i ih =>
    intro ys z out run nd no
    cases run with
    | nil => exact yes
    | step edge _ tail =>
      cases edge
      exact ih (by omega) _ _ _ tail (List.nodup_cons.mp nd).2
        (fun v mem k => no v mem (List.mem_cons_of_mem _ k))

theorem junction (yes : L (jl s))
    (cb : s = c → OK PC col 1 → Limit (d := d) L (s::F) (j b) (some 1))
    (ba : s = b → OK PC col 2 → Limit (d := d) L (s::F) (j a) (some 2))
    (next : ∀ e, s = src e → OK PC col (first e) →
      L (el e) ∧ Limit (d := d) L (s::F) (j (dst e)) (some (last e))) :
    Limit (d := d) L F (j s) col := by
  intro ys z out run nd no
  cases run with
  | nil => exact yes
  | @step x y w pc l z o edge ok tail =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    have clear : ∀ v ∈ s::F, j v ∉ l ++ [z] := by
      rintro v mem
      rcases List.mem_cons.mp mem with rfl|m'
      · exact absent
      · exact fun h => no v m' (List.mem_cons_of_mem _ h)
    cases edge with
    | cb => exact cb rfl ok _ _ _ tail nd' clear
    | ba => exact ba rfl ok _ _ _ tail nd' clear
    | beginC e =>
      have H := next e rfl ok
      exact inside e _ (Nat.le_refl _) H.1 H.2 _ _ _ tail nd' clear

def bounds : E → Label → Prop
  | p, y => y = P ∨ y = A ∨ y = B ∨ y = Q ∨ y = T
  | q, y => y = Q ∨ y = B ∨ y = C ∨ y = U
  | r, y => y = R ∨ y = C
  | u, y => y = U ∨ y = A ∨ y = B ∨ y = C ∨ y = P ∨ y = T ∨ y = W
  | _, _ => True

theorem stop (e : E) :
    Limit (d := d) (bounds e) [] (j (dst e)) (some (last e)) := by
  cases e
  case t | w => exact fun _ _ _ _ _ _ => trivial
  all_goals
    repeat' first
      | apply blocked; decide
      | (apply junction <;> first
          | (intro z; cases z <;> simp [src,dst,first,last,el,bounds,OK,PC])
          | simp [bounds,jl,dst])

theorem bound {e i} {h : i ≤ d.k e} {y : V d}
    (path : Reach (Arc6 d) PC (m e i h) y) : bounds e (tag y) := by
  obtain ⟨ys,o,run,_,nd⟩ := path
  have self : bounds e (el e) := by cases e <;> simp [bounds,el]
  exact inside e i h self (stop e) _ _ _ run nd (by simp)
end Stretch.Six
