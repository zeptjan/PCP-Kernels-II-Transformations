import Fibres
namespace Stretch.Fibre
variable {V : Type} {G : Graph V} {p q : Option Nat} {x y z v : V} {xs : List V}

-- All vertices except v can occur at most once.
def Loose (v : V) (l : List V) := l.Pairwise (fun a b => a = b → a = v)

def Route (G : Graph V) (v x z : V) :=
  x ≠ z ∧ ∃ l q, Run G PC none x l z q ∧ Loose v (l ++ [z])

-- Minimise among subsequences. The final colour is deliberately free.
def Minimal (G : Graph V) (p : Option Nat) (x : V) (l : List V) (z : V) :=
  ∀ {u r}, Run G PC p x u z r → u.Sublist l → l.length ≤ u.length

theorem shorten {xs : List V} {q : Option Nat} (r : Run G PC p x xs z q) :
    ∃ u b, Run G PC p x u z b ∧ u.Sublist xs ∧ Minimal G p x u z := by
  by_cases m : Minimal G p x xs z
  · exact ⟨_,_,r,List.Sublist.refl _,m⟩
  simp only [Minimal,Classical.not_forall] at m
  obtain ⟨u,b,t,s,h⟩ := m
  have dec : u.length < xs.length := Nat.lt_of_not_le h
  obtain ⟨w,a,d,f,k⟩ := shorten t
  exact ⟨_,_,d,f.trans s,k⟩
termination_by xs.length

def Blocked (G : Graph V) (p : Option Nat) (x : V) (l : List V) (z : V) :=
  ∀ {u r}, Run G PC p x u z r → u.Sublist l → False

theorem Minimal.block (m : Minimal G p x (x::xs) z) : Blocked G p x xs z := by
  intro u b t s
  have h := m t (s.cons _)
  have := s.length_le
  simp only [List.length_cons] at h
  omega

theorem Minimal.tail {c} (m : Minimal G p x (x::xs) z)
    (e : G x y c) (ok : OK PC p c) : Minimal G (some c) y xs z := by
  intro u b t s
  exact Nat.le_of_succ_le_succ (m (.step e ok t) (s.cons₂ x))

theorem Blocked.tail {a} (m : Blocked G p x (a::xs) z) : Blocked G p x xs z :=
  fun t s => m t (s.cons _)

theorem departure (r : Run G PC p x xs z q) (mem : v ∈ xs) :
    ∃ y c l, G v y c ∧ Run G PC (some c) y l z q ∧ (v::l).Sublist xs := by
  induction r with
  | nil => simp at mem
  | step e _ t ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst v
      exact ⟨_,_,_,e,t,List.Sublist.refl _⟩
    · obtain ⟨_,_,_,g,k,s⟩ := ih h
      exact ⟨_,_,_,g,k,s.cons _⟩

-- At a later visit, the outgoing colour must clash with any blocked arrival.
theorem Blocked.clash {c l} (m : Blocked G p v xs z)
    (e : G v y c) (t : Run G PC (some c) y l z q)
    (s : (v::l).Sublist xs) : p = some c := by
  cases p with
  | none => exact False.elim (m (.step e trivial t) s)
  | some a =>
    have eq : a = c := Classical.byContradiction fun h => m (.step e h t) s
    rw [eq]

theorem Blocked.miss (m : Blocked G none v xs z) (r : Run G PC p x xs z q) :
    v ∉ xs := by
  intro mem
  obtain ⟨_,_,_,e,t,s⟩ := departure r mem
  cases m.clash e t s

theorem Minimal.end_miss (r : Run G PC p x xs z q) (m : Minimal G p x xs z) :
    z ∉ xs := by
  induction r with
  | nil => simp
  | step e ok _ ih =>
    intro mem
    rcases List.mem_cons.mp mem with h|h
    · subst_vars
      exact m.block .nil (List.nil_sublist _)
    · exact ih (m.tail e ok) h

-- After the first visit to v, the remaining sources have no repetitions.
theorem after_first {a} (r : Run G PC p x xs z q) (m : Minimal G p x xs z)
    (d : Loose v xs) (b : Blocked G a v xs z) : xs.Nodup := by
  induction r with
  | nil => exact .nil
  | @step w y c p l z q e ok t ih =>
    obtain ⟨h,d'⟩ := List.pairwise_cons.mp d
    refine List.nodup_cons.mpr ⟨?_,ih (m.tail e ok) d' b.tail⟩
    intro mem
    have eq := h _ mem rfl
    subst w
    obtain ⟨_,_,_,g,k,s⟩ := departure t mem
    have same := (Blocked.clash b.tail g k s).trans (Blocked.clash m.block g k s).symm
    subst a
    exact b (.step e ok t) (List.Sublist.refl _)

theorem Loose.nodup (d : Loose v xs) (n : v ∉ xs) : xs.Nodup :=
  List.Pairwise.imp_of_mem (R := fun a b => a = b → a = v) (fun ma _ h eq => n (h eq ▸ ma)) d

theorem Minimal.start_simple (r : Run G PC none v xs z q)
    (m : Minimal G none v xs z) (d : Loose v xs) : xs.Nodup := by
  cases r with
  | nil => exact .nil
  | step e ok t =>
    have n := Blocked.miss m.block t
    exact List.nodup_cons.mpr ⟨n,Loose.nodup (List.pairwise_cons.mp d).2 n⟩
end Stretch.Fibre
