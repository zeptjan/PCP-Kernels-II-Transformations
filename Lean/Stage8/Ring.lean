import Exact
import Chain
import Plane
import Undirected
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum
variable {X : Type} {G : Graph X} {x y z v : X} {b n : Nat}
def Link (G : Graph X) (x y : X) :=
  ∃ xs o, Run G AnyTurn none x xs y o ∧ (xs ++ [y]).Nodup
theorem Link.same (x : X) : Link G x x := ⟨[],_,.nil,by simp⟩

theorem Link.drop {xs pr out} (r' : Run G AnyTurn pr x xs y out)
    (nd : (xs ++ [y]).Nodup) (mem : z ∈ xs ++ [y]) : Link G z y := by
  induction r' with
  | nil => simp at mem; subst z; exact same _
  | step edge _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|h'
    · exact ⟨_,_,.step edge trivial ‹_›,nd⟩
    · exact ih (List.nodup_cons.mp nd).2 h'

theorem Link.pre {col} (edge : G x y col) (conn : Link G y z) : Link G x z := by
  obtain ⟨xs,out,r',nd⟩ := conn
  by_cases hit : x ∈ xs ++ [z]
  · exact drop r' nd hit
  have tail : ∃ o, Run G AnyTurn (some col) y xs z o := by
    cases r' with
    | nil => exact ⟨_,.nil⟩
    | step e _ rest => exact ⟨_,.step e trivial rest⟩
  obtain ⟨_,t'⟩ := tail
  exact ⟨_,_,.step edge trivial t',List.nodup_cons.mpr ⟨hit,nd⟩⟩
theorem Link.extend {xs pr out} (r' : Run G PC pr x xs y out) (conn : Link G y z) :
    Link G x z := by
  induction r' with
  | nil => exact conn
  | step edge _ _ ih => exact pre edge (ih conn)
theorem Link.trans (p' : Link G x y) (q' : Link G y z) : Link G x z := by
  obtain ⟨_,_,run,nd⟩ := p'
  generalize hpc : (none : Option Nat) = pr at run
  clear hpc nd
  induction run with
  | nil => exact q'
  | step edge _ _ ih => exact pre edge (ih q')
theorem Link.path (l : Link G x y) (ne : x ≠ y) : Reach G AnyTurn x y := by
  obtain ⟨xs,q,r,d⟩ := l
  exact ⟨_,_,r,by rintro rfl; cases r; contradiction,d⟩

theorem liftRun {Y : Type} {H : Graph Y} {R : Rule} {p l q} (f : X → Y)
    (keep : ∀ {x y c}, G x y c → H (f x) (f y) c) (r : Run G R p x l y q) :
    Run H R p (f x) (l.map f) (f y) q := by
  induction r with
  | nil => exact .nil
  | step e ok _ ih => exact .step (keep e) ok ih

theorem liftReach {Y : Type} {H : Graph Y} {R : Rule} (f : X → Y)
    (inj : ∀ x y, f x = f y → x = y)
    (keep : ∀ {x y c}, G x y c → H (f x) (f y) c) (r : Reach G R x y) :
    Reach H R (f x) (f y) := by
  obtain ⟨l,_,run,ne,nd⟩ := r
  exact ⟨_,_,liftRun f keep run,by simpa,by
    simpa using map_unique nd f (fun a _ d _ => inj a d)⟩

-- n+1 new vertices. For n ≥ 2 the first two colours are 2,b and the closing colour is b.
def aux (b : Nat) : Nat → Nat
  | 0 => b
  | i+1 => third b (aux b i)
def ink (b n i : Nat) := if i = n then b else if n = 1 then 1-b else aux b i
abbrev Pt (X : Type) (n : Nat) := X ⊕ Fin (n+1)
inductive Grow (G : Graph X) (v : X) (b n : Nat) : Graph (Pt X n)
  | old {x y c} : G x y c → Grow G v b n (inl x) (inl y) c
  | start : Grow G v b n (inl v) (inr 0) 2
  | next (i : Nat) (lt : i < n) :
      Grow G v b n (inr ⟨i,by omega⟩) (inr ⟨i+1,by omega⟩) (ink b n i)
  | back : Grow G v b n (inr ⟨n,by omega⟩) (inl v) b

structure Port (G : Graph X) (v : X) (b : Nat) : Prop where
  small : b < 2
  into : ∀ x c, G x v c → c = 2
  out : ∀ y c, G v y c → c = b

theorem nextPort (hn : 2 ≤ n) (hb : b < 2) :
    Port (Grow G v b n) (inr 0) b := by
  refine ⟨hb,?_,?_⟩
  · intro x c e
    generalize eq : (0 : Fin (n+1)) = i at e
    cases e <;> simp_all [Fin.ext_iff]
  · intro y c e
    generalize eq : (0 : Fin (n+1)) = i at e
    cases e <;> simp [Fin.ext_iff] at eq
    · subst_vars; simp [ink,aux,show 0 ≠ n by omega,show n ≠ 1 by omega]
    · omega

def nullG (X : Type) : Graph X := fun _ _ _ => False
abbrev Ring (v : X) (b n : Nat) := Grow (nullG X) v b n

theorem outgoing {i : Fin (n+1)} {z c} (e : Grow G v b n (inr i) z c) :
    c = ink b n i.val := by
  cases e with
  | next => rfl
  | back => simp [ink]

theorem turn (hn : 1 ≤ n) (hb : b < 2) {s t col d} {i : Fin (n+1)}
    (e : Grow G v b n s (inr i) col) (f : Grow G v b n (inr i) t d) :
    col ≠ d := by
  rw [outgoing f]
  by_cases one : n = 1
  · subst n
    cases e with
    | start => simp [ink]; omega
    | next i lt =>
      obtain rfl : i = 0 := by omega
      simp [ink]; omega
  cases e with
  | start => simp [ink,aux,show 0 ≠ n by omega,show n ≠ 1 by omega]; omega
  | next i lt =>
    simp only [ink,if_neg (show i ≠ n by omega),if_neg one]
    split
    · cases i with
      | zero => omega
      | succ j => exact (diff _ _).1
    · exact Ne.symm (diff _ _).2.1

theorem around (v : X) (b n) (i : Fin (n+1)) :
    Link (Ring v b n) (inl v) (inr i) ∧ Link (Ring v b n) (inr i) (inl v) := by
  constructor
  · obtain ⟨i,lt⟩ := i
    induction i with
    | zero => exact Link.pre .start (Link.same _)
    | succ i ih => exact (ih (by omega)).trans (Link.pre (.next i (by omega)) (Link.same _))
  · suffices ∀ k j, k+j=n → ∀ hj, Link (Ring v b n) (inr ⟨j,hj⟩) (inl v) by
      exact this (n-i.val) i.val (by omega) _
    intro k
    induction k with
    | zero =>
      intro j eq hj
      simp at eq; subst j; exact Link.pre .back (Link.same _)
    | succ k ih =>
      intro j eq hj
      exact Link.pre (.next j (by omega)) (ih (j+1) (by omega) _)

theorem ringPC (hn : 1 ≤ n) (hb : b < 2) {s t} (r : Link (Ring v b n) s t)
    (ne : s ≠ t) : Reach (Grow G v b n) PC s t := by
  obtain ⟨l,q,run,pos,nd⟩ := r.path ne
  refine ⟨l,q,?_,pos,nd⟩
  suffices ∀ {p s l q}, Run (Ring v b n) AnyTurn p s l t q →
      (∀ y c, Ring v b n s y c → OK PC p c) → Run (Grow G v b n) PC p s l t q by
    exact this run (by intros; trivial)
  intro p s l q r'
  clear r ne run nd pos
  induction r' with
  | nil => intro; exact .nil
  | @step a d c p l z q e _ _ ih =>
    intro ok
    have lift : Grow G v b n a d c := by
      cases e with
      | old h => exact False.elim h
      | start => exact .start
      | next i lt => exact .next i lt
      | back => exact .back
    refine .step lift (ok _ _ e) (ih ?_)
    intro y u f
    cases d with
    | inr i => exact turn hn hb e f
    | inl x =>
      cases e with
      | old h => exact False.elim h
      | back =>
        cases f with
        | old h => exact False.elim h
        | start => exact (show b ≠ 2 by omega)
end Amp
