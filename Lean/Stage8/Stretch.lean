import Std
namespace Stretch
abbrev Graph (V : Type) := V → V → Nat → Prop
abbrev Rule := Nat → Nat → Prop
def PC : Rule := (· ≠ ·)
def AnyTurn : Rule := fun _ _ => True
def OK (R : Rule) : Option Nat → Nat → Prop
  | none, _ => True
  | some a, b => R a b

variable {V : Type} {G : Graph V} {R : Rule} {m : Nat}

-- The list records the source of each step, omitting the final vertex.
inductive Run (G : Graph V) (R : Rule) :
    Option Nat → V → List V → V → Option Nat → Prop
  | nil : Run G R p x [] x p
  | step : G x y c → OK R p c → Run G R (some c) y xs z q →
      Run G R p x (x::xs) z q

def Reach (G : Graph V) (R : Rule) (x y : V) :=
  ∃ xs q, Run G R none x xs y q ∧ xs ≠ [] ∧ (xs ++ [y]).Nodup

structure Kernel (G : Graph V) (R : Rule) (K : V → Prop) : Prop where
  independent : ∀ x y, K x → K y → ¬ Reach G R x y
  absorbs : ∀ x, ¬ K x → ∃ y, K y ∧ Reach G R x y

structure Arc (G : Graph V) where
  src : V
  dst : V
  col : Nat
  valid : G src dst col

structure Scheme (R : Rule) (m : Nat) where
  ink : Nat → Nat → Nat
  zero : ∀ c, ink c 0 = c
  top : ∀ c, ink c m = c
  allowed : ∀ c i, i < m → R (ink c (i+1)) (ink c i)
  blocked : ∀ c i, i < m → ¬ R (ink c (i+1)) (ink c (i+1))

inductive Node (G : Graph V) (m : Nat)
  | old (v : V)
  | mid (e : Arc G) (i : Fin m)
  | sink (e : Arc G) (i : Fin m)
open Node

def entry (e : Arc G) : (k : Nat) → k ≤ m → Node G m
  | 0, _ => old e.dst
  | k+1, h => mid e ⟨k,h⟩

inductive Expand (G : Graph V) (s : Scheme R m) : Graph (Node G m)
  | start (e : Arc G) : Expand G s (old e.src) (entry e m (by omega)) e.col
  | forward (e : Arc G) (i : Fin m) :
      Expand G s (mid e i) (entry e i.val (Nat.le_of_lt i.isLt)) (s.ink e.col i.val)
  | leave (e : Arc G) (i : Fin m) :
      Expand G s (mid e i) (sink e i) (s.ink e.col (i.val+1))

def block (e : Arc G) : (k : Nat) → k ≤ m → List (Node G m)
  | 0, _ => []
  | k+1, h => mid e ⟨k,h⟩ :: block e k (by omega)

def proj : List (Node G m) → List V
  | [] => []
  | old x :: xs => x :: proj xs
  | mid _ _ :: xs | sink _ _ :: xs => proj xs

theorem mem_proj (x : V) (xs : List (Node G m)) : x ∈ proj xs ↔ old x ∈ xs := by
  induction xs with
  | nil => simp [proj]
  | cons a xs ih => cases a <;> simp [proj,ih]

theorem proj_nodup {xs : List (Node G m)} (h : xs.Nodup) : (proj xs).Nodup := by
  induction xs with
  | nil => simp [proj]
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    cases a <;> simp [proj,mem_proj,ih ht,hn]

@[simp] theorem length_block (e : Arc G) (k : Nat) (h : k ≤ m) :
    (block e k h).length = k := by
  induction k <;> simp_all [block]

@[simp] theorem proj_block (e : Arc G) (k : Nat) (h : k ≤ m) (xs) :
    proj (block e k h ++ xs) = proj xs := by
  induction k <;> simp_all [block,proj]

theorem block_mem {e : Arc G} {k} {h : k ≤ m} {a} (ha : a ∈ block e k h) :
    ∃ i : Fin m, a = mid e i ∧ i.val < k := by
  induction k with
  | zero => simp [block] at ha
  | succ k ih =>
    simp only [block,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact ⟨_,rfl,by simp⟩
    · obtain ⟨i,rfl,hi⟩ := ih ha
      exact ⟨i,rfl,by omega⟩

theorem block_simple (e : Arc G) (k) (h : k ≤ m) : (block e k h).Nodup := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun ha => ?_,ih _⟩
    obtain ⟨i,eq,hi⟩ := block_mem ha
    cases eq
    simp at hi

variable {s : Scheme R m} {T : Rule}

theorem sink_stop {e : Arc G} {i p xs z q}
    (h : Run (Expand G s) T p (sink e i) xs z q) : z = sink e i ∧ xs = [] := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | step a _ _ => cases a

-- Any run ending at an old vertex must finish every chain it enters.
theorem drain (e : Arc G) (k) (h : k ≤ m) (ys) (z : V) (q) :
    Run (Expand G s) T (some (s.ink e.col k)) (entry e k h) ys (old z) q ↔
    ∃ tail, ys = block e k h ++ tail ∧
      (∀ i, i < k → T (s.ink e.col (i+1)) (s.ink e.col i)) ∧
      Run (Expand G s) T (some e.col) (old e.dst) tail (old z) q := by
  induction k generalizing ys with
  | zero => simp [entry,block,s.zero]
  | succ k ih =>
    simp only [entry,block,List.cons_append]
    constructor
    · intro H
      cases H with
      | step a ok rest =>
        cases a with
        | leave => cases (sink_stop rest).1
        | forward =>
          obtain ⟨tail,rfl,ht,hr⟩ := (ih (by omega) _).mp rest
          refine ⟨tail,rfl,?_,hr⟩
          intro i hi
          by_cases he : i=k
          · subst i; exact ok
          · exact ht i (by omega)
    · rintro ⟨tail,rfl,ht,hr⟩
      exact .step (.forward e ⟨k,h⟩) (ht k (by omega))
        ((ih (by omega) _).mpr ⟨tail,rfl,fun i hi => ht i (by omega),hr⟩)

theorem full (e : Arc G) (ys) (z : V) (q) :
    Run (Expand G s) T (some e.col) (entry e m (by omega)) ys (old z) q ↔
    ∃ tail, ys = block e m (by omega) ++ tail ∧
      (∀ i, i < m → T (s.ink e.col (i+1)) (s.ink e.col i)) ∧
      Run (Expand G s) T (some e.col) (old e.dst) tail (old z) q := by
  simpa only [s.top] using drain (s:=s) (T:=T) e m (by omega) ys z q

theorem contract {p x ys z q}
    (h : Run (Expand G s) T p (old x) ys (old z) q) :
    Run G T p x (proj ys) z q ∧ ys.length = (m+1)*(proj ys).length := by
  cases h with
  | nil => exact ⟨.nil,by simp [proj]⟩
  | step a ok rest =>
    cases a with
    | start e =>
      obtain ⟨tail,rfl,_,hr⟩ := (full e _ _ _).mp rest
      obtain ⟨hc,hl⟩ := contract hr
      simp only [proj,proj_block,List.length_cons,List.length_append,length_block,Nat.mul_succ]
      exact ⟨.step e.valid ok hc,by omega⟩
termination_by ys.length
decreasing_by simp_all only [List.length_cons,List.length_append,length_block]; omega

theorem lift_run (s : Scheme R m) {p x xs z q} (h : Run G T p x xs z q)
    (ht : ∀ c i, i < m → T (s.ink c (i+1)) (s.ink c i)) (hd : xs.Nodup) :
    ∃ ys, Run (Expand G s) T p (old x) ys (old z) q ∧ ys.Nodup ∧ proj ys = xs ∧
      ∀ e i, mid e i ∈ ys → e.src ∈ xs := by
  induction h with
  | nil => exact ⟨[],.nil,by simp,rfl,by simp⟩
  | @step x y c p xs z q a ok rest ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨ys,hr,hy,hp,hm⟩ := ih hd
    let e : Arc G := ⟨x,y,c,a⟩
    refine ⟨old x :: (block e m (by omega) ++ ys),
      .step (.start e) ok ((full e _ _ _).mpr ⟨ys,rfl,ht c,hr⟩),?_,by simp [proj,hp],?_⟩
    · apply List.nodup_cons.mpr
      constructor
      · rw [← mem_proj,proj_block,hp]; exact hn
      · apply List.nodup_append.mpr
        refine ⟨block_simple _ _ _,hy,?_⟩
        rintro a ha b hb rfl
        obtain ⟨i,rfl,_⟩ := block_mem ha
        exact hn (hm _ _ hb)
    · intro f i hi
      simp only [List.mem_cons,List.mem_append,reduceCtorEq,false_or] at hi
      rcases hi with hb|hy
      · obtain ⟨j,he,_⟩ := block_mem hb
        cases he
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm _ _ hy)

theorem simple_end {α : Type} {xs : List α} {y} :
    (xs ++ [y]).Nodup ↔ xs.Nodup ∧ y ∉ xs := by
  simp [List.nodup_append]
  grind

theorem reach_transfer (G : Graph V) (s : Scheme R m) (x y : V) :
    Reach (Expand G s) R (old x) (old y) ↔ Reach G R x y := by
  constructor
  · rintro ⟨ys,q,h,hn,hd⟩
    obtain ⟨hc,hl⟩ := contract h
    obtain ⟨hd,hy⟩ := simple_end.mp hd
    refine ⟨_,_,hc,?_,simple_end.mpr ⟨proj_nodup hd,by rwa [mem_proj]⟩⟩
    intro he
    simp [he,hn] at hl
  · rintro ⟨xs,q,h,hn,hd⟩
    obtain ⟨hd,hy⟩ := simple_end.mp hd
    obtain ⟨ys,hr,hd,hp,_⟩ := lift_run s h s.allowed hd
    refine ⟨_,_,hr,?_,simple_end.mpr ⟨hd,by rwa [← mem_proj,hp]⟩⟩
    rintro rfl
    exact hn hp.symm

def Safe (s : Scheme R m) (p : Option Nat) : Node G m → Prop
  | old _ => True
  | mid e i => p = some (s.ink e.col (i.val+1))
  | sink _ _ => False

theorem entry_safe (s : Scheme R m) (e : Arc G) (k) (h : k ≤ m) :
    Safe s (some (s.ink e.col k)) (entry e k h) := by
  cases k <;> simp [entry,Safe]

theorem safe_run {p x xs z q} (h : Run (Expand G s) R p x xs z q) :
    Safe s p x → Safe s q z := by
  induction h with
  | nil => exact id
  | step a ok _ ih =>
    intro hs
    apply ih
    cases a with
    | start e => simpa only [s.top] using entry_safe s e m (by omega)
    | forward e i => exact entry_safe s e i.val _
    | leave e i =>
      simp only [Safe] at hs
      rw [hs] at ok
      exact False.elim (s.blocked e.col i.val i.isLt ok)

def extend (K : V → Prop) : Node G m → Prop
  | old v => K v
  | mid _ _ => False
  | sink _ _ => True

theorem forced {K : Node G m → Prop} (h : Kernel (Expand G s) R K) :
    K = extend (G:=G) (m:=m) (fun v => K (old v)) := by
  funext a
  apply propext
  have must : ∀ e i, K (sink e i) := by
    intro e i
    apply Classical.byContradiction
    intro hn
    obtain ⟨z,_,_,_,hr,hne,_⟩ := h.absorbs _ hn
    exact hne (sink_stop hr).2
  cases a with
  | old => exact Iff.rfl
  | sink e i => exact iff_true_intro (must e i)
  | mid e i =>
    apply iff_false_intro
    intro hk
    exact h.independent _ _ hk (must e i)
      ⟨_,_,.step (.leave e i) trivial .nil,by simp,by simp⟩

theorem kernel_transfer (G : Graph V) (s : Scheme R m) (K : V → Prop) :
    Kernel (Expand G s) R (extend K) ↔ Kernel G R K := by
  constructor
  · intro h
    constructor
    · intro x y hx hy hr
      exact h.independent (old x) (old y) hx hy ((reach_transfer _ _ _ _).mpr hr)
    · intro x hx
      obtain ⟨y,hy,hr⟩ := h.absorbs (old x) hx
      cases y with
      | old y => exact ⟨y,hy,(reach_transfer _ _ _ _).mp hr⟩
      | mid => contradiction
      | sink =>
        obtain ⟨_,_,hr,_⟩ := hr
        exact False.elim (safe_run hr trivial)
  · intro h
    constructor
    · intro x y hx hy hr
      cases x with
      | mid => contradiction
      | sink =>
        obtain ⟨_,_,hr,hn,_⟩ := hr
        exact hn (sink_stop hr).2
      | old x =>
        cases y with
        | old y => exact h.independent x y hx hy ((reach_transfer _ _ _ _).mp hr)
        | mid => contradiction
        | sink =>
          obtain ⟨_,_,hr,_⟩ := hr
          exact safe_run hr trivial
    · intro x hx
      cases x with
      | sink => exact False.elim (hx trivial)
      | old x =>
        obtain ⟨y,hy,hr⟩ := h.absorbs x hx
        exact ⟨old y,hy,(reach_transfer _ _ _ _).mpr hr⟩
      | mid e i =>
        exact ⟨sink e i,trivial,_,_,.step (.leave e i) trivial .nil,by simp,by simp⟩

theorem existence (G : Graph V) (s : Scheme R m) :
    (∃ K, Kernel (Expand G s) R K) ↔ ∃ K, Kernel G R K := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨_,(kernel_transfer G s _).mp ((forced h) ▸ h : Kernel (Expand G s) R
      (extend (fun v => K (old v))))⟩
  · rintro ⟨K,h⟩
    exact ⟨_,(kernel_transfer G s _).mpr h⟩
end Stretch
