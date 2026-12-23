import Stretch

/- Stage 6. Each original sink gets its own new vertex. The only arcs
   involving it are the exit and return arcs of that pair. -/
namespace Stretch.Pairs
variable {V : Type} {G : Graph V}

def Terminal (G : Graph V) (v : V) := ∀ w c, ¬ G v w c
abbrev Sink (G : Graph V) := { v // Terminal G v }

inductive Point (G : Graph V)
  | old (v : V)
  | mate (s : Sink G)
open Point

inductive Joined (G : Graph V) (a b : V → Nat) : Graph (Point G)
  | keep {x y c} : G x y c → Joined G a b (old x) (old y) c
  | out (s : Sink G) : Joined G a b (old s.val) (mate s) (a s.val)
  | back (s : Sink G) : Joined G a b (mate s) (old s.val) (b s.val)

def Swapped (T : Sink G → Prop) (v : V) := ∃ h : Terminal G v, T ⟨v,h⟩

@[simp] theorem swapped_sink (T : Sink G → Prop) (s : Sink G) :
    Swapped T s.val ↔ T s :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨s.property,h⟩⟩

def Cut (G : Graph V) (a : V → Nat) (T : Sink G → Prop) : Graph V :=
  fun x y c => G x y c ∧ (Swapped T y → c ≠ a y)

variable {a b : V → Nat} {T : Sink G → Prop}

-- Only the last arc of an old path can enter an original sink.
theorem cut_run {p x xs y q} (hn : xs ≠ []) :
    Run (Cut G a T) PC p x xs y q ↔
      Run G PC p x xs y q ∧ (Swapped T y → OK PC q (a y)) := by
  induction xs generalizing x p with
  | nil => contradiction
  | cons z zs ih =>
    constructor
    · intro h
      cases h with
      | step e ok r =>
        by_cases empty : zs = []
        · subst zs
          cases r
          exact ⟨.step e.1 ok .nil,e.2⟩
        · obtain ⟨r',last⟩ := (ih empty).mp r
          exact ⟨.step e.1 ok r',last⟩
    · rintro ⟨h,last⟩
      cases h with
      | step e ok r =>
        by_cases empty : zs = []
        · subst zs
          cases r
          exact .step ⟨e,last⟩ ok .nil
        · refine .step ⟨e,?_⟩ ok ((ih empty).mpr ⟨r,last⟩)
          rintro ⟨hs,_⟩
          cases r with
          | nil => contradiction
          | step f _ _ => exact False.elim (hs _ _ f)

def base : Point G → V
  | old v => v
  | mate s => s.val

def extra : Point G → List (Point G)
  | old _ => []
  | mate s => [old s.val]

def lastOK (a : V → Nat) : Point G → Option Nat → Prop
  | old _, _ => True
  | mate s, q => OK PC q (a s.val)

-- A simple path starting in the old graph cannot go out and back.
theorem pull {p x xs z q} (h : Run (Joined G a b) PC p (old x) xs z q)
    (d : (xs ++ [z]).Nodup) :
    ∃ ys r, Run G PC p x ys (base z) r ∧ lastOK a z r ∧
      xs = ys.map old ++ extra z := by
  induction xs generalizing p x with
  | nil =>
    cases h
    exact ⟨[],_,.nil, trivial,rfl⟩
  | cons u us ih =>
    cases h with
    | step e ok tail =>
      cases e with
      | keep f =>
        obtain ⟨ys,r,h',last,eq⟩ := ih tail (List.nodup_cons.mp d).2
        exact ⟨_ ,r,.step f ok h',last,by simp [eq]⟩
      | out s =>
        cases tail with
        | nil => exact ⟨[],_,.nil,ok,rfl⟩
        | step e' _ more =>
          cases e' with
          | back =>
            cases more <;> simp at d

theorem push {p x xs y q} (h : Run G PC p x xs y q)
    {zs z r} (tail : Run (Joined G a b) PC q (old y) zs z r) :
    Run (Joined G a b) PC p (old x) (xs.map old ++ zs) z r := by
  induction h with
  | nil => exact tail
  | step e ok _ ih => exact .step (.keep e) ok (ih tail)

theorem old_simple (l : List V) :
    (l.map (old (G := G))).Nodup ↔ l.Nodup := by
  induction l with
  | nil => simp
  | cons v l ih => simp [List.nodup_cons,ih]

-- This is used only at non-sink sources. It excludes mistaking a
-- one-step exit from an old sink for a positive-length old path.
theorem transfer (x : V) (hx : ¬ Terminal G x) (z : Point G) :
    Reach (Joined G a b) PC (old x) z ↔
      ∃ ys r, Run G PC none x ys (base z) r ∧ ys ≠ [] ∧
        (ys ++ [base z]).Nodup ∧ lastOK a z r := by
  constructor
  · rintro ⟨xs,q,h,hn,d⟩
    obtain ⟨ys,r,run,last,eq⟩ := pull h d
    subst xs
    refine ⟨ys,r,run,?_,?_,last⟩
    · intro e
      subst ys
      cases z with
      | old v => exact hn rfl
      | mate s =>
        change Run G PC none x [] s.val r at run
        cases run
        exact hx s.property
    · rw [← old_simple (G := G),List.map_append]
      cases z with
      | old => simpa [extra,base] using d
      | mate => simpa [extra,base] using (simple_end.mp d).1
  · rintro ⟨ys,r,h,ne,d,last⟩
    rw [← old_simple (G := G),List.map_append] at d
    cases z with
    | old y =>
      refine ⟨_,_,push h (.nil (x := old y)),by simp [ne],?_⟩
      simpa [base] using d
    | mate s =>
      refine ⟨_,_,push h (.step (.out s) last .nil),by simp,?_⟩
      exact simple_end.mpr ⟨d,by simp⟩

theorem unchanged {x y : V} (hx : ¬ Terminal G x) (hy : ¬ Swapped T y) :
    Reach (Joined G a b) PC (old x) (old y) ↔ Reach (Cut G a T) PC x y := by
  rw [transfer x hx]
  constructor
  · rintro ⟨l,r,h,ne,d,_⟩
    exact ⟨l,r,(cut_run ne).mpr ⟨h,fun h' => False.elim (hy h')⟩,ne,d⟩
  · rintro ⟨l,r,h,ne,d⟩
    exact ⟨l,r,((cut_run ne).mp h).1,ne,d,trivial⟩

theorem exchanged {x : V} {s : Sink G} (hx : ¬ Terminal G x) (hs : T s) :
    Reach (Joined G a b) PC (old x) (mate s) ↔ Reach (Cut G a T) PC x s.val := by
  rw [transfer x hx]
  constructor
  · rintro ⟨l,r,h,ne,d,last⟩
    exact ⟨l,r,(cut_run ne).mpr ⟨h,fun _ => last⟩,ne,d⟩
  · rintro ⟨l,r,h,ne,d⟩
    obtain ⟨h',last⟩ := (cut_run ne).mp h
    exact ⟨l,r,h',ne,d,last ((swapped_sink T s).mpr hs)⟩
end Stretch.Pairs
