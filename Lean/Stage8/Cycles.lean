import Stretch
namespace Stretch
open Node
variable {V : Type} {G : Graph V} {R : Rule} {m : Nat} {s : Scheme R m}

-- Quantifying over every possible root checks every turn, including the closing one.
def Good (G : Graph V) (R : Rule) :=
  ∀ x y c xs q, G x y c → Run G AnyTurn (some c) y xs x q →
    (x::xs).Nodup → OK R q c

def Circuit (G : Graph V) (x : V) (n : Nat) :=
  ∃ xs q, Run G AnyTurn none x xs x q ∧ xs.Nodup ∧ xs.length = n ∧ 0 < n

def GirthAtLeast (G : Graph V) (b : Nat) :=
  ∀ x n, Circuit G x n → b ≤ n

def Mark (s : Scheme R m) (p : Option Nat) : Node G m → Prop
  | mid e i => p = some (s.ink e.col (i.val+1))
  | _ => True

theorem marked_step {x y c} (h : Expand G s x y c) : Mark s (some c) y := by
  have hm (e : Arc G) (k) (hk : k ≤ m) :
      Mark s (some (s.ink e.col k)) (entry e k hk) := by
    cases k <;> simp [entry,Mark]
  cases h with
  | start e => simpa only [s.top] using hm e m (by omega)
  | forward e i => exact hm e i.val _
  | leave => trivial

theorem marked {p x xs y q} (h : Run (Expand G s) AnyTurn p x xs y q) :
    Mark s p x → Mark s q y := by
  induction h with
  | nil => exact id
  | step a _ _ ih => exact fun _ => ih (marked_step a)

theorem good_transfer (s : Scheme R m) (hg : Good G R) : Good (Expand G s) R := by
  intro x y c xs q a hr hd
  have hm := marked hr (marked_step a)
  cases a with
  | leave => cases (sink_stop hr).1
  | forward e i =>
    simp only [Mark] at hm
    rw [hm]
    exact s.allowed e.col i.val i.isLt
  | start e =>
    obtain ⟨tail,rfl,_,ht⟩ := (full e _ _ _).mp hr
    have hp := proj_nodup hd
    simp only [proj,proj_block] at hp
    exact hg _ _ _ _ _ e.valid (contract ht).1 hp

theorem old_circuits (G : Graph V) (s : Scheme R m) (x : V) (n : Nat) :
    Circuit (Expand G s) (old x) n ↔ ∃ k, Circuit G x k ∧ n = (m+1)*k := by
  constructor
  · rintro ⟨ys,q,hr,hd,rfl,hn⟩
    obtain ⟨hc,hl⟩ := contract hr
    refine ⟨_,⟨_,_,hc,proj_nodup hd,rfl,?_⟩,hl⟩
    apply Nat.pos_of_ne_zero
    intro he
    simp only [he,Nat.mul_zero] at hl -- [he] at hl
    omega
  · rintro ⟨k,⟨xs,q,hr,hd,rfl,hn⟩,rfl⟩
    obtain ⟨ys,ht,hy,hp,_⟩ := lift_run s hr (by intros; trivial) hd
    exact ⟨_,_,ht,hy,by rw [(contract ht).2,hp],Nat.mul_pos (by omega) hn⟩

theorem rotate_run {p x xs z q c y} (h : Run G AnyTurn p x xs z q)
    (a : G z y c) (p' : Option Nat) : Run G AnyTurn p' x (xs ++ [z]) y (some c) := by
  induction h generalizing p' with
  | nil => exact .step a (by cases p' <;> trivial) .nil
  | step b _ _ ih => exact .step b (by cases p' <;> trivial) (ih a _)

theorem rotate {x n} (h : Circuit G x n) : ∃ y c, G x y c ∧ Circuit G y n := by
  obtain ⟨xs,q,hr,hd,rfl,hn⟩ := h
  cases hr with
  | nil => simp at hn
  | step a _ rest =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    exact ⟨_,_,a,_,_,rotate_run rest a none,simple_end.mpr ⟨hd,hx⟩,by simp,hn⟩

theorem no_sink_cycle {e : Arc G} {i n} : ¬ Circuit (Expand G s) (sink e i) n := by
  intro h
  obtain ⟨_,_,a,_⟩ := rotate h
  cases a

theorem follow_chain (e : Arc G) (k) (hk : k ≤ m) {n}
    (h : Circuit (Expand G s) (entry e k hk) n) :
    Circuit (Expand G s) (old e.dst) n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [entry] at h
    obtain ⟨_,_,a,hc⟩ := rotate h
    cases a with
    | leave => exact False.elim (no_sink_cycle hc)
    | forward => exact ih _ hc

theorem cycle_lengths (G : Graph V) (s : Scheme R m) (n : Nat) :
    (∃ x, Circuit (Expand G s) x n) ↔ ∃ x k, Circuit G x k ∧ n = (m+1)*k := by
  constructor
  · rintro ⟨a,ha⟩
    cases a with
    | sink => exact False.elim (no_sink_cycle ha)
    | old x => exact ⟨x,(old_circuits _ _ _ _).mp ha⟩
    | mid e i => exact ⟨e.dst,(old_circuits _ _ _ _).mp
        (follow_chain e (i.val+1) i.isLt ha)⟩
  · rintro ⟨x,h⟩
    exact ⟨_,(old_circuits _ _ _ _).mpr h⟩

theorem girth_transfer (s : Scheme R m) {b} (hg : GirthAtLeast G b) :
    GirthAtLeast (Expand G s) ((m+1)*b) := by
  intro x n h
  obtain ⟨y,k,hk,rfl⟩ := (cycle_lengths G s n).mp ⟨x,h⟩
  exact Nat.mul_le_mul_left _ (hg _ _ hk)

def Bipartite (G : Graph V) := ∃ f : V → Bool, ∀ x y c, G x y c → f x ≠ f y
def side : Node G m → Bool
  | old _ => false
  | mid _ i => decide ((i.val+1)%2 = 1)
  | sink _ i => decide (i.val%2 = 1)

theorem bipartite (G : Graph V) (s : Scheme R m) (hm : m%2 = 1) :
    Bipartite (Expand G s) := by
  have hs (e : Arc G) (k) (hk : k ≤ m) :
      side (entry e k hk) = decide (k%2=1) := by cases k <;> rfl
  refine ⟨side,?_⟩
  intro x y c h
  cases h <;> (try rw [hs]) <;> simp [side,hm] <;> omega

def alt (c : Nat) := if c = 0 then 1 else 0
def third (c : Nat) := if c ≤ 1 then 2 else 1

-- Position i is counted backwards from the last arc, which has index 0.
def paint (m c i : Nat) :=
  if i = m then c
  else if m%2 = 1 ∧ i+1 = m then alt c
  else if m%2 = 1 ∧ i+2 = m then third c
  else if i%2 = 0 then c else alt c

def properScheme (m : Nat) (hm : 2 ≤ m) : Scheme PC m where
  ink := paint m
  zero := by intro c; unfold paint; (repeat' split) <;> omega
  top := by intro c; simp [paint]
  allowed := by
    intro c i hi
    have ha : alt c ≠ c := by unfold alt; split <;> omega
    have hb : third c ≠ c := by unfold third; split <;> omega
    have hd : third c ≠ alt c := by unfold third alt; (repeat' split) <;> omega
    unfold PC paint
    (repeat' split) <;> omega
  blocked := by simp [PC]

def Palette (G : Graph V) (b : Nat) := ∀ x y c, G x y c → c < b
theorem palette_transfer (hm : 2 ≤ m) {b} (hb : 3 ≤ b) (hg : Palette G b) :
    Palette (Expand G (properScheme m hm)) b := by
  have hp (e : Arc G) (i) : paint m e.col i < b := by
    have := hg _ _ _ e.valid
    unfold paint alt third
    (repeat' split) <;> omega
  intro x y c a
  cases a with
  | start e => exact hg _ _ _ e.valid
  | forward e i => exact hp e i.val
  | leave e i => exact hp e (i.val+1)

def UniqueColour (G : Graph V) := ∀ x y a b, G x y a → G x y b → a = b

theorem unique_colour (G : Graph V) (s : Scheme R m) (hm : 0 < m) :
    UniqueColour (Expand G s) := by
  have dne (e f : Arc G) (k) (hk : k ≤ m) (i : Fin m) :
      entry e k hk ≠ sink f i := by cases k <;> simp [entry]
  have inj (e f : Arc G) (h : entry (m:=m) e m (by omega) = entry (m:=m) f m (by omega)) :
      e = f := by
    cases m with
    | zero => omega
    | succ => simp [entry] at h; exact h
  intro x y a b ha hb
  cases ha with
  | start e =>
    generalize hx : old e.src = x at hb
    generalize hy : entry (m:=m) e m (by omega) = y at hb
    cases hb with
    | start f => rw [inj e f hy]
    | forward | leave => contradiction
  | forward e i =>
    generalize hy : entry e i.val (Nat.le_of_lt i.isLt) = y at hb
    cases hb with
    | forward => rfl
    | leave => exact False.elim (dne _ _ _ _ _ hy)
  | leave e i =>
    generalize hy : sink e i = y at hb
    cases hb with
    | leave => rfl
    | forward => exact False.elim (dne _ _ _ _ _ hy.symm)
end Stretch
