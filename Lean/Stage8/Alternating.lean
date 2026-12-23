import Std
/- Step 2 with the Pass 2 extensions. Lean 4.26.0. No external libraries. See the accompanying
   review note for the hypotheses, sources and limits of the formal claims. -/

-- Repair
/- Finite repair under the outgoing-colour assumption. Assign to each
vertex the colour of all its outgoing arcs, and any colour to sinks.
A path records a positive number of arcs. The recursive step deletes
its first vertex before constructing the suffix, enforcing simplicity. -/
namespace Repair
universe u v
variable {X : Type u} {C : Type v}
abbrev Part (X : Type u) := X → Prop
abbrev Rel (X : Type u) := X → X → Prop
def sub (U W : Part X) := ∀ x, U x → W x
def dropV (U : Part X) (x : X) : Part X := fun t => U t ∧ t ≠ x

inductive AP (E : Rel X) (c : X → C) : Part X → X → X → Prop where
  | one {U x y} : U x → U y → x ≠ y → E x y → AP E c U x y
  | more {U x z y} : U x → E x z → c x ≠ c z → AP E c (dropV U x) z y → AP E c U x y

structure Kernel (U : Part X) (R : Rel X) (K : Part X) : Prop where
  inside : sub K U
  independent : ∀ x y, x ≠ y → K x → K y → ¬R x y
  absorbs : ∀ x, U x → ¬K x → ∃ y, K y ∧ R x y

variable {E : Rel X} {c : X → C} {U W : Part X} {x y : X}
theorem AP.ends (p : AP E c U x y) : U x ∧ U y ∧ x ≠ y := by
  induction p with
  | one a b n _ => exact ⟨a,b,n⟩
  | more a _ _ _ ih => exact ⟨a,ih.2.1.1,Ne.symm ih.2.1.2⟩

theorem AP.up (p : AP E c U x y) (s : sub U W) : AP E c W x y := by
  induction p generalizing W with
  | one a b n e => exact .one (s _ a) (s _ b) n e
  | more a e d _ ih => exact .more (s _ a) e d (ih fun t h => ⟨s t h.1,h.2⟩)

-- If a proposed prepended vertex already occurs, take the suffix from it.
theorem AP.avoid (p : AP E c U x y) (a : X) (h : y ≠ a) :
    AP E c (dropV U a) x y ∨ AP E c U a y := by
  induction p with
  | @one U x y b d n e =>
    by_cases hx : x = a
    · subst a; exact .inr (.one b d n e)
    · exact .inl (.one ⟨b,hx⟩ ⟨d,h⟩ n e)
  | @more U x z y b e d t ih =>
    by_cases hx : x = a
    · subst a; exact .inr (.more b e d t)
    · rcases ih h with q|q
      · exact .inl (.more ⟨b,hx⟩ e d (q.up fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩))
      · exact .inr (q.up fun _ m => m.1)

def Change (E : Rel X) (c : X → C) : Rel X := fun x y => E x y ∧ c x ≠ c y
def HasSink (R : Rel X) (U : Part X) :=
  ∀ B : Part X, sub B U → (∃ x, B x) → ∃ x, B x ∧ ∀ y, B y → ¬R x y
def Perfect (E : Rel X) (U : Part X) :=
  ∀ S : Part X, sub S U → ∃ K, Kernel S E K

-- The ordinary kernel of the sinks of Change works on all of U.
theorem bySinks (perfect : Perfect E U) (h : HasSink (Change E c) U) :
    ∃ K, Kernel U (AP E c U) K := by
  classical
  let S : Part X := fun x => U x ∧ ∀ y, U y → ¬Change E c x y
  obtain ⟨K,k⟩ := perfect S (fun _ a => a.1)
  refine ⟨K,fun x hx => (k.inside x hx).1,?_,?_⟩
  · intro x y ne kx ky p
    cases p with
    | one _ _ _ e => exact k.independent _ _ ne kx ky e
    | more _ e d t => exact (k.inside _ kx).2 _ t.ends.1.1 ⟨e,d⟩
  · intro a ua na
    apply Classical.byContradiction; intro fail
    let B : Part X := fun x => U x ∧ ¬ K x ∧ ¬∃ y, K y ∧ AP E c U x y
    obtain ⟨x,b,last⟩ := h B (fun _ m => m.1) ⟨a,ua,na,fail⟩
    have sx : S x := by
      refine ⟨b.1,?_⟩
      intro z uz e
      by_cases kz : K z
      · exact b.2.2 ⟨z,kz,.one b.1 uz (fun eq => b.2.1 (eq ▸ kz)) e.1⟩
      apply last z _ e
      refine ⟨uz,kz,?_⟩
      rintro ⟨y,ky,p⟩
      apply b.2.2
      refine ⟨y,ky,?_⟩
      rcases p.avoid x (fun eq => b.2.1 (eq ▸ ky)) with t|t
      · exact .more b.1 e.1 e.2 t
      · exact t
    obtain ⟨y,ky,e⟩ := k.absorbs x sx b.2.1
    exact b.2.2 ⟨y,ky,.one b.1 (k.inside y ky).1 (fun eq => b.2.1 (eq ▸ ky)) e⟩

-- A vertex-simple chain of zero or more edges. The closing arc of a
-- cycle is given separately. Every edge in Change compares its source
-- colour with the NEXT source colour, also across the closing turn.
inductive Chain (R : Rel X) : Part X → X → X → Prop where
  | nil {S y} : S y → Chain R S y y
  | cons {S x z y} : S x → R x z → Chain R (dropV S x) z y → Chain R S x y

def NoAltCycle (E : Rel X) (c : X → C) (U : Part X) :=
  ∀ x y, Change E c x y → ¬ Chain (Change E c) U y x

variable {R : Rel X}
theorem Chain.extend {a z : X} (p : Chain R W a x)
    (inU : sub W U) (fresh : ¬W z) (hz : U z) (e : R x z) : Chain R U a z := by
  induction p generalizing U with
  | nil t =>
    exact .cons (inU _ t) e (.nil ⟨hz,fun eq => fresh (eq ▸ t)⟩)
  | cons t r _ ih =>
    exact .cons (inU _ t) r (ih (fun _ h => ⟨inU _ h.1,h.2⟩)
      (fun h => fresh h.1) ⟨hz,fun eq => fresh (eq ▸ t)⟩ e)

def Covered (U : Part X) (l : List X) := ∀ x, U x → x ∈ l

theorem Chain.up {a b : X} (p : Chain R W a b) (s : sub W U) : Chain R U a b := by
  induction p generalizing U with
  | nil t => exact .nil (s _ t)
  | cons t r _ ih => exact .cons (s _ t) r (ih fun _ h => ⟨s _ h.1,h.2⟩)

-- Follow edges while maintaining a simple path from every visited
-- vertex to the current one. Encountering a visited vertex closes a cycle.
theorem finiteSink (l : List X) (cover : Covered U l) (no : NoAltCycle E c U) :
    HasSink (Change E c) U := by
  classical
  rintro B b ⟨x,bx⟩
  apply Classical.byContradiction
  intro none
  have go : ∀ n : Nat, ∀ rem : List X, rem.length ≤ n →
      ∀ (S : Part X) (a : X), B a → sub S U →
      (∀ z, B z → ¬S z → z ∈ rem) →
      (∀ z, S z → Chain (Change E c) S z a) → S a → False := by
    intro n
    induction n with
    | zero =>
      intro rem len S a ba s avail paths sa
      apply none
      refine ⟨a,ba,?_⟩
      intro z bz e
      by_cases old : S z
      · exact no a z e ((paths z old).up s)
      · have h := List.length_pos_of_mem (avail z bz old)
        omega
    | succ n ih =>
      intro rem len S a ba s avail paths sa
      apply none
      refine ⟨a,ba,?_⟩
      intro z bz e
      by_cases old : S z
      · exact no a z e ((paths z old).up s)
      have mem := avail z bz old
      let T : Part X := fun t => S t ∨ t = z
      have incl : sub S T := fun _ h => .inl h
      have tz : T z := .inr rfl
      refine ih (rem.erase z) (by rw [List.length_erase_of_mem mem]; omega)
        T z bz ?_ ?_ ?_ tz
      · rintro t (ht|rfl)
        · exact s _ ht
        · exact b _ bz
      · intro t bt missing
        have ne : t ≠ z := fun eq => missing (.inr eq)
        exact (List.mem_erase_of_ne ne).mpr (avail t bt (fun h => missing (.inl h)))
      · rintro t (ht|rfl)
        · exact (paths t ht).extend incl old tz e
        · exact .nil tz
  refine go l.length l (Nat.le_refl _) (fun t => t = x) x bx ?_ ?_ ?_ rfl
  · rintro t rfl; exact b _ bx
  · exact fun t bt _ => cover t (b t bt)
  · rintro t rfl; exact .nil rfl

theorem finiteRepair (l : List X) (cover : Covered U l)
    (perfect : Perfect E U) (no : NoAltCycle E c U) :
    ∀ S : Part X, sub S U → ∃ K, Kernel S (AP E c S) K := by
  intro S s
  exact bySinks (fun T h => perfect T (fun _ t => s _ (h _ t)))
    (fun B h => finiteSink l cover no B (fun _ t => s _ (h _ t)))

-- Ordinary kernels of bipartite digraphs via a greatest fixed point
-- on one side. This does not require any finiteness assumption.
def Bip (E : Rel X) (L : Part X) :=
  ∀ x y, E x y → (L x ↔ ¬ L y)

theorem bipPerfect {L : Part X} (bip : Bip E L) : Perfect E U := by
  classical
  intro S _
  let avoid : Part X → Part X := fun A x => ∀ y, A y → ¬E x y
  let right : Part X → Part X := fun A x => S x ∧ ¬ L x ∧ avoid A x
  let F : Part X → Part X := fun A x => S x ∧ L x ∧ avoid (right A) x
  have mono {A B : Part X} (incl : sub A B) : sub (F A) (F B) := by
    rintro x ⟨sx,lx,h⟩
    refine ⟨sx,lx,?_⟩
    rintro y ⟨sy,ny,g⟩
    exact h y ⟨sy,ny,fun z hz => g z (incl z hz)⟩
  let A : Part X := fun x => ∃ T : Part X, sub T (F T) ∧ T x
  have post : sub A (F A) := by
    rintro x ⟨T,h,t⟩
    exact mono (A:=T) (B:=A) (fun z tz => ⟨T,h,tz⟩) x (h x t)
  have pre : sub (F A) A := fun _ h => ⟨F A,mono post,h⟩
  refine ⟨fun x => A x ∨ right A x,?_,?_,?_⟩
  · rintro x (a|b)
    · exact (post _ a).1
    · exact b.1
  · rintro x y _ (a|b) (d|f) e
    · exact (bip _ _ e).mp (post _ a).2.1 (post _ d).2.1
    · exact (post _ a).2.2 y f e
    · exact b.2.2 y d e
    · exact b.2.1 ((bip _ _ e).mpr f.2.1)
  · intro x sx n
    apply Classical.byContradiction
    intro none
    apply n
    by_cases hx : L x
    · exact .inl (pre x ⟨sx,hx,fun y h e => none ⟨y,.inr h,e⟩⟩)
    · exact .inr ⟨sx,hx,fun y h e => none ⟨y,.inl h,e⟩⟩

#print axioms finiteRepair
#print axioms bipPerfect
end Repair

-- Family
open Repair

namespace Family
set_option maxHeartbeats 5000000
abbrev B := Fin 3
abbrev T := Fin 6
abbrev V := B × T
-- One independent switch for each odd position in each block.
abbrev Mask := B → B → Bool
def col (u : V) := u.2.val % 3
def leftSide (u : V) := u.2.val % 2 = 0
def rot (u : V) : V := (u.1,u.2+1)
def jump (u : V) : V := (u.1+1,u.2+3)
def chord (u : V) : V := (u.1,u.2+3)
def slot (t : T) : B := Fin.ofNat 3 (t.val / 2)
def edge (m : Mask) (u v : V) : Prop :=
  v = rot u ∨ v = jump u ∨ (¬ leftSide u ∧ m u.1 (slot u.2) = true ∧ v = chord u)
abbrev P (m : Mask) (S : Part V) := AP (edge m) col S
def Full (U : Part V) (b : B) := ∀ t, U (b,t)
def allV : Part V := fun _ => True
variable {m : Mask} {x y : V} {U : Part V} {b : B}

theorem bip (m : Mask) : Bip (edge m) leftSide := by
  have r : ∀ i : B, ∀ t : T, (leftSide (i,t) ↔ ¬leftSide (rot (i,t))) ∧
    (leftSide (i,t) ↔ ¬leftSide (jump (i,t))) ∧
    (leftSide (i,t) ↔ ¬leftSide (chord (i,t))) := by
      unfold leftSide; decide +kernel
  rintro ⟨i,t⟩ v (rfl|rfl|⟨_,_,rfl⟩)
  · exact (r i t).1
  · exact (r i t).2.1
  · exact (r i t).2.2

theorem changing (e : edge m x y) (d : col x ≠ col y) : y = rot x := by
  have h : ∀ i : B, ∀ t : T, col (i,t) = col (jump (i,t)) ∧
    col (i,t) = col (chord (i,t)) := by decide +kernel
  rcases e with a|rfl|⟨_,_,rfl⟩
  · exact a
  · exact (d (h x.1 x.2).1).elim
  · exact (d (h x.1 x.2).2).elim

-- Only the final edge can change blocks, with a unique predecessor.
theorem scope (p : P m U x y) :
    y.1 = x.1 ∨ (y.1 = x.1+1 ∧ U (x.1,y.2+3)) := by
  have flip : ∀ t : T, t + 3 + 3 = t := by decide
  induction p with
  | @one S u v hu _ _ e =>
    rcases e with rfl|rfl|⟨_,_,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨rfl,by simpa only [jump,flip] using hu⟩
    · exact .inl rfl
  | more _ e d _ ih =>
    rw [changing e d] at ih
    exact ih.imp_right (fun t => ⟨t.1,t.2.1⟩)

theorem keep (p : P m U x y) (hx : x.1 ≠ b) (hy : y.1 ≠ b) :
    P m (fun t => U t ∧ t.1 ≠ b) x y := by
  induction p with
  | one a c n e => exact .one ⟨a,hx⟩ ⟨c,hy⟩ n e
  | more a e d _ ih =>
    have t := ih (by rw [changing e d]; exact hx) hy
    exact .more ⟨a,hx⟩ e d (t.up (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩))

-- Certificates use ONLY the two compulsory moves. The list contains
-- intermediate vertices, with both endpoints supplied separately.
def firstOK (b : B) (u v : V) : Bool :=
  u.1 == b && (v == rot u || v == jump u)
def good (b : B) (x y : V) : List V → Bool
  | [] => firstOK b x y && x != y
  | z::zs => firstOK b x z && x != y && !(z::zs).contains x &&
             col x != col z && good b z y zs

theorem readPath {l : List V} (g : good b x y l = true)
    (start : U x) (fin : U y) (mid : ∀ w, w ∈ l → U w) : P m U x y := by
  have edgeOK : ∀ a d, firstOK b a d = true → edge m a d := by
    intro a d h
    simp [firstOK] at h
    exact h.2.imp_right Or.inl
  induction l generalizing U x with
  | nil =>
    simp only [good,Bool.and_eq_true,bne_iff_ne] at g
    exact .one start fin g.2 (edgeOK _ _ g.1)
  | cons z zs ih =>
    simp only [good,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
      Bool.eq_false_iff] at g
    obtain ⟨⟨⟨⟨e,n⟩,fresh⟩,d⟩,tail⟩ := g
    have mem : ∀ w, w ∈ z::zs → dropV U x w :=
      fun w h => ⟨mid _ h,fun eq => fresh (List.contains_iff_mem.mpr (eq ▸ h))⟩
    exact .more start (edgeOK _ _ e) d (ih tail (mem z (by simp))
      ⟨fin,Ne.symm n⟩ (fun _ h => mem _ (.tail _ h)))

def route (b : B) (p : T) (y : V) : List V :=
  let n := if b = y.1 then (y.2-p).val - 1 else (y.2+3-p).val
  (List.range n).map (fun i => (b,p + Fin.ofNat 6 (i+1)))

theorem reach (full : Full U x.1) (endU : U y) (ne : x ≠ y)
    (loc : y.1 = x.1 ∨ y.1 = x.1+1) : P m U x y := by
  have cert : ∀ i : B, ∀ p : T, ∀ j : B, ∀ q : T, (i,p) ≠ (j,q) →
      (j=i ∨ j=i+1) → good i (i,p) (j,q) (route i p (j,q)) = true := by
    decide +kernel
  refine readPath (b:=x.1) (l:=route x.1 x.2 y)
    (cert x.1 x.2 y.1 y.2 ne loc) (full _) endU ?_
  intro w hw
  simp only [route,List.mem_map] at hw
  obtain ⟨i,_,rfl⟩ := hw
  exact full _

theorem noKernel (m : Mask) : ¬∃ K, Kernel allV (P m allV) K := by
  rintro ⟨K,h⟩
  have nonempty : ∃ u, K u := by
    by_cases k : K (0,0)
    · exact ⟨_,k⟩
    · obtain ⟨v,kv,_⟩ := h.absorbs (0,0) trivial k
      exact ⟨_,kv⟩
  obtain ⟨u,k⟩ := nonempty
  have only (v : V) (kv : K v) : u = v := by
    apply Classical.byContradiction
    intro ne
    have tri : ∀ i j : B, j = i ∨ j = i+1 ∨ i = j+1 := by decide
    rcases tri u.1 v.1 with e|e|e
    · exact h.independent u v ne k kv (reach (fun _ => trivial) trivial ne (.inl e))
    · exact h.independent u v ne k kv (reach (fun _ => trivial) trivial ne (.inr e))
    · exact h.independent v u (Ne.symm ne) kv k (reach (fun _ => trivial) trivial (Ne.symm ne) (.inr e))
  let w : V := (u.1+1,0)
  have skip : ∀ i : B, i ≠ i+1 ∧ i ≠ i+1+1 := by decide
  have nw : ¬ K w := fun kw => (skip u.1).1 (congrArg Prod.fst (only w kw))
  obtain ⟨v,kv,r⟩ := h.absorbs w trivial nw
  have eq := only v kv
  subst v
  exact (scope r).elim (skip u.1).1 (fun h => (skip u.1).2 h.1)

-- When no block is full, a nonempty subset cannot be closed under
-- taking successors in the auxiliary graph of colour changes.
theorem broken (m : Mask) (h : ∀ i, ¬ Full U i) :
    ∃ K, Kernel U (P m U) K := by
  apply bySinks (bipPerfect (bip m))
  rintro D s ⟨⟨i,t⟩,ht⟩
  apply Classical.byContradiction
  intro bad
  have step (r : T) (hr : D (i,r)) : D (i,r+1) := by
    apply Classical.byContradiction
    intro miss
    apply bad
    refine ⟨(i,r),hr,?_⟩
    intro y hy ch
    rw [changing ch.1 ch.2] at hy
    exact miss hy
  have cover : ∀ p q : T, q=p ∨ q=p+1 ∨ q=p+1+1 ∨ q=p+1+1+1 ∨
      q=p+1+1+1+1 ∨ q=p+1+1+1+1+1 := by decide
  have a := step _ ht
  have d := step _ a
  have e := step _ d
  have f := step _ e
  have g := step _ f
  apply h i
  intro q
  apply s
  rcases cover t q with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ht
  · exact a
  · exact d
  · exact e
  · exact f
  · exact g

def cut (U : Part V) (b : B) : Part V := fun t => U t ∧ t.1 ≠ b

theorem restore {K : Part V} (full : Full U b) (prev : ¬ Full U (b+2))
    (k : Kernel (cut U b) (P m (cut U b)) K) :
    ∃ J, Kernel U (P m U) J := by
  classical
  have inside (u : V) (ku : K u) := k.inside u ku
  have ind (u v : V) (n : u ≠ v) (ku : K u) (kv : K v) (p : P m U u v) :=
    k.independent u v n ku kv (keep p (inside _ ku).2 (inside _ kv).2)
  have old (u : V) (hu : U u) (un : ¬K u) (out : u.1 ≠ b) :
      ∃ v, K v ∧ P m U u v := by
    obtain ⟨v,kv,r⟩ := k.absorbs u ⟨hu,out⟩ un
    exact ⟨v,kv,r.up (fun _ a => a.1)⟩
  by_cases hit : ∃ v, K v ∧ v.1 = b+1
  · obtain ⟨v,kv,loc⟩ := hit
    refine ⟨K,fun _ a => (inside _ a).1,ind,?_⟩
    intro u hu un
    by_cases here : u.1 = b
    · refine ⟨v,kv,reach (by rw [here]; exact full) (inside _ kv).1
        (fun eq => un (eq ▸ kv)) (.inr ?_)⟩
      rw [here]; exact loc
    · exact old _ hu un here
  · have miss : ∃ t, ¬ U (b+2,t) := Classical.byContradiction fun n =>
      prev (fun t => Classical.byContradiction (fun f => n ⟨t,f⟩))
    obtain ⟨t,absent⟩ := miss
    let p : V := (b,t+3)
    have hp : p.1 = b := rfl
    have up : U p := full _
    have outside (v : V) (kv : K v) (r : P m U v p) : False := by
      rcases scope r with same|⟨eq,pre⟩
      · exact (inside _ kv).2 (same.symm.trans hp)
      · have minus : ∀ a b : B, b = a+1 → a=b+2 := by decide
        have flip : ∀ q : T, q+3+3=q := by decide
        have vb := minus v.1 b (hp.symm.trans eq)
        change U (v.1,t+3+3) at pre
        rw [vb,flip] at pre
        exact absent pre
    refine ⟨fun u => K u ∨ u=p,?_,?_,?_⟩
    · rintro u (ku|rfl)
      · exact (inside u ku).1
      · exact up
    · rintro u v n (ku|eu) (kv|ev) path
      · exact ind _ _ n ku kv path
      · subst v; exact outside _ ku path
      · subst u
        rcases scope path with same|next
        · exact (inside _ kv).2 (same.trans hp)
        · exact hit ⟨v,kv,next.1⟩
      · exact n (eu.trans ev.symm)
    · intro u hu un
      by_cases here : u.1 = b
      · exact ⟨p,.inr rfl,reach (by rw [here]; exact full) up
          (fun eq => un (.inr eq)) (.inl (hp.trans here.symm))⟩
      · obtain ⟨v,kv,r⟩ := old u hu (fun q => un (.inl q)) here
        exact ⟨v,.inl kv,r⟩

theorem boundary (missing : ∃ v, ¬U v) (someFull : ∃ b, Full U b) :
    ∃ i, Full U i ∧ ¬ Full U (i+2) := by
  obtain ⟨⟨j,t⟩,no⟩ := missing
  obtain ⟨b,h⟩ := someFull
  by_cases a : Full U (b+2)
  · refine ⟨b+2,a,fun d => no ?_⟩
    have tri : ∀ p q : B, q=p ∨ q=p+2 ∨ q=p+2+2 := by decide
    rcases tri b j with rfl|rfl|rfl
    · exact h _
    · exact a _
    · exact d _
  · exact ⟨b,h,a⟩

theorem minimal (m : Mask) (missing : ∃ v, ¬ U v) :
    ∃ K, Kernel U (P m U) K := by
  classical
  have go : ∀ n : Nat, ∀ l : List B, l.length ≤ n → ∀ S : Part V,
      (∃ v, ¬ S v) → (∀ i, Full S i → i ∈ l) → ∃ K, Kernel S (P m S) K := by
    intro n
    induction n with
    | zero =>
      intro l len S _ cov
      exact broken m (fun i f => by have z := List.length_pos_of_mem (cov i f); omega)
    | succ n ih =>
      intro l len S miss cov
      by_cases ex : ∃ i, Full S i
      · obtain ⟨i,hi,prev⟩ := boundary miss ex
        have mem := cov i hi
        obtain ⟨K,k⟩ := ih (l.erase i) (by rw [List.length_erase_of_mem mem]; omega)
          (cut S i) ⟨(i,0),fun h => h.2 rfl⟩ (by
            intro j h
            have ne : j ≠ i := (h 0).2
            exact (List.mem_erase_of_ne ne).mpr (cov j (fun t => (h t).1)))
        exact restore hi prev k
      · exact broken m (fun i f => ex ⟨i,f⟩)
  have fin : ∀ i : B, i ∈ ([0,1,2] : List B) := by decide
  exact go 3 [0,1,2] (by decide) U missing (fun i _ => fin i)

-- Exactly 512 distinct labelled graphs. Each triple of switches is
-- encoded by a number below eight, with one base-eight digit per block.
def digit (n : Fin 8) (t : B) : Bool :=
  decide ((n.val / 2^t.val) % 2 = 1)
def pack (a b d : Bool) : Fin 8 :=
  ⟨a.toNat + 2*b.toNat + 4*d.toNat,by cases a <;> cases b <;> cases d <;> decide⟩
def code (n : Fin 512) : Mask := fun i =>
  digit (Fin.ofNat 8 (n.val / 8^i.val))
def back (m : Mask) : Nat :=
  let row (i : B) := (pack (m i 0) (m i 1) (m i 2)).val
  row 0 + 8*row 1 + 64*row 2

theorem decode (n : Fin 512) : back (code n) = n.val := by
  have h : ∀ d : Fin 8, pack (digit d 0) (digit d 1) (digit d 2) = d := by decide
  simp only [back,code,h]
  change n.val / 1 % 8 + 8*(n.val / 8 % 8) + 64*(n.val / 64 % 8) = n.val
  omega

theorem allCodes (m : Mask) : ∃ n, code n = m := by
  have row (f : B → Bool) : ∃ d, digit d = f := by
    have h : ∀ a b d : Bool, digit (pack a b d) 0 = a ∧ digit (pack a b d) 1 = b ∧
        digit (pack a b d) 2 = d := by decide
    refine ⟨pack (f 0) (f 1) (f 2),?_⟩
    funext i
    have e := h (f 0) (f 1) (f 2)
    have tri : ∀ j : B, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases tri i with rfl|rfl|rfl
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  obtain ⟨a,ha⟩ := row (m 0)
  obtain ⟨b,hb⟩ := row (m 1)
  obtain ⟨d,hd⟩ := row (m 2)
  let n : Fin 512 := ⟨a.val + 8*b.val + 64*d.val,by omega⟩
  refine ⟨n,?_⟩
  funext i
  have tri : ∀ j : B, j=0 ∨ j=1 ∨ j=2 := by decide
  have de : ∀ q : Fin 8, ∀ t : B, Fin.ofNat 8 (n.val / 8^t.val) = q → code n t = digit q :=
    fun q t h => congrArg digit h
  rcases tri i with rfl|rfl|rfl
  · exact (de a 0 (Fin.ext (by change n.val / 1 % 8 = a.val; unfold n; simp; omega))).trans ha
  · exact (de b 1 (Fin.ext (by change n.val / 8 % 8 = b.val; unfold n; simp; omega))).trans hb
  · exact (de d 2 (Fin.ext (by change n.val / 64 % 8 = d.val; unfold n; simp; omega))).trans hd

def oddPos (j : B) := Fin.ofNat 6 (2*j.val+1)
theorem readSwitch (m : Mask) (i j : B) :
    edge m (i,oddPos j) (chord (i,oddPos j)) ↔ m i j = true := by
  have h : ∀ a t : B, chord (a,oddPos t) ≠ rot (a,oddPos t) ∧
      chord (a,oddPos t) ≠ jump (a,oddPos t) ∧ ¬ leftSide (a,oddPos t) ∧
      slot (oddPos t) = t := by unfold leftSide; decide
  obtain ⟨r,jp,l,q⟩ := h i j
  simp [edge,r,jp,l,q]

theorem distinct : Function.Injective (fun n => edge (code n)) := by
  intro a b h
  change edge (code a) = edge (code b) at h
  have eq : code a = code b := by
    funext i j
    have e : code a i j = true ↔ code b i j = true := by
      rw [← readSwitch,← readSwitch,h]
    exact Bool.eq_iff_iff.mpr e
  exact Fin.ext ((decode a).symm.trans ((congrArg back eq).trans (decode b)))

theorem family512 :
    Function.Injective (fun n => edge (code n)) ∧
    (∀ m, ∃ n, code n = m) ∧
    ∀ m : Mask, Bip (edge m) leftSide ∧ Perfect (edge m) allV ∧
      (¬∃ K, Kernel allV (P m allV) K) ∧
      ∀ S : Part V, (∃ v, ¬ S v) → ∃ K, Kernel S (P m S) K :=
  ⟨distinct,allCodes,fun m => ⟨bip m,bipPerfect (bip m),noKernel m,fun _ => minimal m⟩⟩

#print axioms family512
end Family

-- Corollaries
open Repair
namespace Family

-- Each vertex chooses one colour for all its exits. Thus specifying a
-- source function, as finiteRepair does, also allows sinks (any value).
def Arc (m : Mask) (u v : V) (d : Nat) := edge m u v ∧ d = col u

theorem sourceRule (m : Mask) :
    ∀ u v w d e, Arc m u v d → Arc m u w e → d = e :=
  fun _ _ _ _ _ h g => h.2.trans g.2.symm

theorem notMono (m : Mask) : ¬ ∃ d, ∀ x y, edge m x y → col x = d := by
  rintro ⟨d,h⟩
  have a : (0 : Nat) = d := h (0,0) (rot (0,0)) (.inl rfl)
  have z : (1 : Nat) = d := h (0,1) (rot (0,1)) (.inl rfl)
  omega

-- A stronger premise than the one on strongly connected monochromatic
-- subgraphs in Thm 4: every induced shadow is kernel-perfect.
theorem obstruction (m : Mask) :
    (∀ S : Part V, Perfect (edge m) S) ∧
    (∀ u v w d e, Arc m u v d → Arc m u w e → d = e) ∧
    (¬∃ d, ∀ x y, edge m x y → col x = d) ∧
    (¬∃ K, Kernel allV (P m allV) K) ∧
    (∀ S : Part V, (∃ v, ¬ S v) → ∃ K, Kernel S (P m S) K) :=
  ⟨fun _ => bipPerfect (bip m),sourceRule m,notMono m,noKernel m,fun _ => minimal m⟩

-- For fixed b, six rotations make a simple alternating cycle. Thus
-- these examples are outside the scope of the repair.
theorem hasCycle (m : Mask) : ¬ NoAltCycle (edge m) col allV := by
  intro h
  apply h (0,5) (0,0) ⟨.inl rfl,by decide⟩
  apply Chain.cons (z:=(0,1)) (by trivial) ⟨.inl rfl, by decide⟩
  apply Chain.cons (z:=(0,2)) (by simp [dropV,allV]) ⟨.inl rfl, by decide⟩
  apply Chain.cons (z:=(0,3)) (by simp [dropV,allV]) ⟨.inl rfl, by decide⟩
  apply Chain.cons (z:=(0,4)) (by simp [dropV,allV]) ⟨.inl rfl, by decide⟩
  apply Chain.cons (z:=(0,5)) (by simp [dropV,allV]) ⟨.inl rfl, by decide⟩
  exact .nil (by simp [dropV,allV])

-- All full graphs have the same reachability. No such assumption
-- is made when vertices have been removed.
theorem closure (m : Mask) (x y : V) : P m allV x y ↔
    x ≠ y ∧ (y.1=x.1 ∨ y.1=x.1+1) := by
  constructor
  · intro p
    exact ⟨p.ends.2.2,(scope p).imp_right And.left⟩
  · rintro ⟨n,h⟩
    exact reach (fun _ => trivial) trivial n h

#print axioms obstruction
#print axioms hasCycle
#print axioms closure
end Family

namespace Repair
theorem bipartiteRepair {X C : Type} {U L : Part X} {E : Rel X} {c : X → C}
    (l : List X) (cover : Covered U l) (bip : Bip E L) (no : NoAltCycle E c U) :
    ∀ S : Part X, sub S U → ∃ K, Kernel S (AP E c S) K :=
  finiteRepair l cover (bipPerfect bip) no
#print axioms bipartiteRepair
end Repair

namespace Family
-- Direct check in the separate reviewer's (position, layer) coordinates.
abbrev Coord := T × B
def mapIn (x : Coord) : V := (Fin.ofNat 3 x.1.val, Fin.ofNat 6 (3*x.1.val + 4*x.2.val))
def mapOut (u : V) : Coord := (Fin.ofNat 6 (3*u.2.val + 4*u.1.val),Fin.ofNat 3 u.2.val)
def reviewed (x y : Coord) :=
  (y.1=x.1+1 ∧ y.2=x.2) ∨ (y.1=x.1+3 ∧ y.2=x.2+1)
theorem correspondence :
    (∀ x, mapOut (mapIn x) = x) ∧ (∀ u, mapIn (mapOut u) = u) ∧
    (∀ x, col (mapIn x) = x.2.val) ∧
    (∀ x y, reviewed x y ↔ edge (fun _ _ => false) (mapIn x) (mapIn y)) := by
  have a : ∀ i : T, ∀ j : B, mapOut (mapIn (i,j)) = (i,j) := by decide +kernel
  have b : ∀ i : B, ∀ j : T, mapIn (mapOut (i,j)) = (i,j) := by decide +kernel
  have c : ∀ i : T, ∀ j : B, col (mapIn (i,j)) = j.val := by decide +kernel
  have d : ∀ i : T, ∀ j : B, ∀ k : T, ∀ r : B,
      reviewed (i,j) (k,r) ↔ edge (fun _ _ => false) (mapIn (i,j)) (mapIn (k,r)) := by
    unfold reviewed edge leftSide
    decide +kernel
  exact ⟨fun ⟨i,j⟩ => a i j,fun ⟨i,j⟩ => b i j,fun ⟨i,j⟩ => c i j,
         fun ⟨i,j⟩ ⟨k,r⟩ => d i j k r⟩
#print axioms correspondence
end Family

-- Seven

/- Independent check of the unrestricted reading of Corollary 4, p. 286,
   Delgado-Escalante and Galeana-Sanchez, Ars Combinatoria 90 (2009).
   Lean 4.26.0. Run with "lean Seven.lean". No project imports. -/
namespace Seven

inductive V where | a | b | c | x | y | z | s
  deriving DecidableEq, Repr
inductive Colour where | red | blue | green
  deriving DecidableEq, Repr
open V Colour

-- The nine constructors are the entire arc table.
inductive Arc : V → V → Colour → Prop where
 | ax : Arc a x red
 | xb : Arc x b blue
 | by' : Arc b y blue
 | yc : Arc y c green
 | cz : Arc c z green
 | za : Arc z a red
 | xs : Arc x s red
 | ys : Arc y s blue
 | zs : Arc z s green

theorem simple {u v i j} (e : Arc u v i) (f : Arc u v j) : i = j := by
  cases e <;> cases f <;> rfl

def side : V → Bool
 | a | b | c | s => false
 | x | y | z => true

theorem crosses {u v i} (e : Arc u v i) : side v = !(side u) := by
  cases e <;> rfl

-- Forget the colours completely. Walk n u v includes repeated vertices.
inductive Walk : Nat → V → V → Prop where
 | nil : Walk 0 u u
 | step : Arc u v i → Walk n v w → Walk (n+1) u w

theorem parity {n u v} (p : Walk n u v) :
    n % 2 = 0 ↔ side u = side v := by
  induction p with
  | nil => simp
  | @step u v i n w e _ ih =>
    rw [crosses e] at ih
    cases huv : side u <;> cases hw : side w <;>
      simp [huv, hw] at ih ⊢ <;> omega

theorem noOddClosedWalk (n : Nat) (u : V) (p : Walk n u u) : n % 2 = 0 :=
  (parity p).mpr rfl

-- Store the source of each arc. Append the final endpoint for the simplicity test.
inductive Run : Option Colour → V → List V → V → Prop where
 | nil : Run last u [] u
 | step : Arc u v i → last ≠ some i → Run (some i) v rest w →
     Run last u (u::rest) w

def Reach (u v : V) := ∃ l, Run none u l v ∧ l ≠ [] ∧ (l ++ [v]).Nodup

structure Kernel (K : V → Prop) : Prop where
  independent : ∀ u v, u ≠ v → K u → K v → ¬Reach u v
  absorbs : ∀ u, ¬K u → ∃ v, K v ∧ Reach u v

theorem direct {u v i} (e : Arc u v i) : Reach u v := by
  refine ⟨[u], .step e (by simp) .nil, by simp, ?_⟩
  cases e <;> decide

theorem sink {v} : ¬Reach s v := by
  rintro ⟨l,r,h,_⟩
  cases r with
  | nil => exact h rfl
  | step e _ _ => cases e

-- The next three arguments examine at most three arcs. A third arc is blocked.
theorem fromA {v} (h : Reach a v) : v = x ∨ v = b := by
  obtain ⟨l,r,ne,_⟩ := h
  cases r with
  | nil => exact (ne rfl).elim
  | step e _ r =>
    cases e
    cases r with
    | nil => exact .inl rfl
    | step f ok r =>
      cases f with
      | xs => exact (ok rfl).elim
      | xb =>
        cases r with
        | nil => exact .inr rfl
        | step g ok _ => cases g; exact (ok rfl).elim

theorem fromB {v} (h : Reach b v) : v = y ∨ v = c := by
  obtain ⟨l,r,ne,_⟩ := h
  cases r with
  | nil => exact (ne rfl).elim
  | step e _ r =>
    cases e
    cases r with
    | nil => exact .inl rfl
    | step f ok r =>
      cases f with
      | ys => exact (ok rfl).elim
      | yc =>
        cases r with
        | nil => exact .inr rfl
        | step g ok _ => cases g; exact (ok rfl).elim

theorem fromC {v} (h : Reach c v) : v = z ∨ v = a := by
  obtain ⟨l,r,ne,_⟩ := h
  cases r with
  | nil => exact (ne rfl).elim
  | step e _ r =>
    cases e
    cases r with
    | nil => exact .inl rfl
    | step f ok r =>
      cases f with
      | zs => exact (ok rfl).elim
      | za =>
        cases r with
        | nil => exact .inr rfl
        | step g ok _ => cases g; exact (ok rfl).elim

theorem noKernel : ¬∃ K, Kernel K := by
  rintro ⟨K,h⟩
  have hs : K s := by
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,p⟩ := h.absorbs s no
    exact sink p
  have nx : ¬K x := fun hx => h.independent x s (by decide) hx hs (direct .xs)
  have ny : ¬K y := fun hy => h.independent y s (by decide) hy hs (direct .ys)
  have nz : ¬K z := fun hz => h.independent z s (by decide) hz hs (direct .zs)
  have ab : Reach a b :=
    ⟨[a,x], .step .ax (by decide) (.step .xb (by decide) .nil), by decide, by decide⟩
  have bc : Reach b c :=
    ⟨[b,y], .step .by' (by decide) (.step .yc (by decide) .nil), by decide, by decide⟩
  have ca : Reach c a :=
    ⟨[c,z], .step .cz (by decide) (.step .za (by decide) .nil), by decide, by decide⟩
  have force {u i v} (ni : ¬K i) (r : ∀ {t}, Reach u t → t = i ∨ t = v)
      (no : ¬K u) : K v := by
    obtain ⟨t,kt,p⟩ := h.absorbs u no
    rcases r p with rfl | rfl
    · exact (ni kt).elim
    · exact kt
  by_cases ka : K a
  · have nb : ¬K b := fun kb => h.independent a b (by decide) ka kb ab
    exact h.independent c a (by decide) (force ny fromB nb) ka ca
  · have kb := force nx fromA ka
    have nc : ¬K c := fun kc => h.independent b c (by decide) kb kc bc
    exact ka (force nz fromC nc)

def OneColourPerSource := ∀ u v w i j, Arc u v i → Arc u w j → i = j

theorem check :
    (∀ n u, Walk n u u → n % 2 = 0) ∧ (¬∃ K, Kernel K) ∧ ¬OneColourPerSource :=
  ⟨noOddClosedWalk, noKernel, fun h => (by decide : blue ≠ red) (h x b s blue red .xb .xs)⟩

#print axioms check
end Seven

-- SevenMinimal
namespace Seven
open V Colour
abbrev Part := V → Prop
def inGraph (U : Part) (p q : V) :=
  ∃ l, Run none p l q ∧ l ≠ [] ∧ (l ++ [q]).Nodup ∧ (∀ v, v ∈ l ++ [q] → U v)

-- Exact alternating reachability inside each induced graph.
def row (U K : Part) : Part
  | a => K x ∨ (U x ∧ K b)
  | b => K y ∨ (U y ∧ K c)
  | c => K z ∨ (U z ∧ K a)
  | x => K b ∨ K s
  | y => K c ∨ K s
  | z => K a ∨ K s
  | s => False

variable {U K : Part} {p q : V}
theorem toRow (k : K q) (h : inGraph U p q) : row U K p := by
  obtain ⟨l,r,ne,_,mem⟩ := h
  cases r with
  | nil => exact (ne rfl).elim
  | step e _ r =>
    cases r with
    | nil => cases e <;> simp [row,k]
    | step f ok t =>
      cases e <;> cases f <;> try exact (ok rfl).elim
      all_goals
        cases t with
        | nil =>
          simp at mem
          simp [row,k,mem]
        | step g block _ => cases g; exact (block rfl).elim

theorem toPath (incl : Repair.sub K U) (u : U p) (h : row U K p) :
    ∃ q, K q ∧ inGraph U p q := by
  have step {v i} (e : Arc p v i) (m : K v) : ∃ q, K q ∧ inGraph U p q := by
    refine ⟨v,m,[p],.step e (by simp) .nil,by simp,?_,?_⟩
    · cases e <;> decide
    · simp [u,incl _ m]
  cases p with
  | a =>
    rcases h with n|⟨d,n⟩
    · exact step .ax n
    · exact ⟨b,n,[a,x],.step .ax (by decide) (.step .xb (by decide) .nil),
        by decide,by decide,by simp [u,d,incl _ n]⟩
  | b =>
    rcases h with n|⟨d,n⟩
    · exact step .by' n
    · exact ⟨c,n,[b,y],.step .by' (by decide) (.step .yc (by decide) .nil),
        by decide,by decide,by simp [u,d,incl _ n]⟩
  | c =>
    rcases h with n|⟨d,n⟩
    · exact step .cz n
    · exact ⟨a,n,[c,z],.step .cz (by decide) (.step .za (by decide) .nil),
        by decide,by decide,by simp [u,d,incl _ n]⟩
  | x => exact Or.elim h (step .xb) (step .xs)
  | y => exact Or.elim h (step .yc) (step .ys)
  | z => exact Or.elim h (step .za) (step .zs)
  | s => exact False.elim h

def Fix (U K : Part) := ∀ v, K v ↔ U v ∧ ¬row U K v
theorem criterion : Repair.Kernel U (inGraph U) K ↔ Fix U K := by
  constructor
  · intro t v
    constructor
    · intro k
      refine ⟨t.inside v k,fun h => ?_⟩
      obtain ⟨q,m,l,r,n,d,mem⟩ := toPath t.inside (t.inside _ k) h
      have ne : v ≠ q := by
        cases r with
        | nil => exact (n rfl).elim
        | step e _ _ => simp at d; grind
      exact t.independent v q ne k m (by exact ⟨l,r,n,d,mem⟩)
    · rintro ⟨u,no⟩
      apply Classical.byContradiction
      intro nk
      obtain ⟨q,m,h⟩ := t.absorbs _ u nk
      exact no (toRow m h)
  · intro h
    have incl : Repair.sub K U := fun i n => ((h i).mp n).1
    refine ⟨incl,?_,?_⟩
    · exact fun i j _ a' b' t => ((h i).mp a').2 (toRow b' t)
    · intro i d n
      exact toPath incl d (Classical.byContradiction fun t => n ((h i).mpr ⟨d,t⟩))

-- Substitute three consecutive equations. On a proper subset there
-- is always a break, so the starting value beyond the third is irrelevant.
def nextVal (U : Part) (p q : V) (t : Prop) := U p ∧ ¬(U q ∧ (¬ U s ∨ t))
def A (U : Part) := nextVal U a x (nextVal U b y (nextVal U c z False))
def B (U : Part) := nextVal U b y (nextVal U c z (nextVal U a x False))
def C (U : Part) := nextVal U c z (nextVal U a x (nextVal U b y False))
def answer (U : Part) : Part
  | a => A U
  | b => B U
  | c => C U
  | x => U x ∧ ¬ (B U ∨ U s)
  | y => U y ∧ ¬ (C U ∨ U s)
  | z => U z ∧ ¬ (A U ∨ U s)
  | s => U s

theorem solution (miss : ∃ v, ¬U v) : Fix U (answer U) := by
  have h : ¬(U a ∧ U b ∧ U c ∧ U x ∧ U y ∧ U z ∧ U s) := by
    obtain ⟨v,n⟩ := miss
    cases v <;> grind
  intro i
  cases i <;> simp only [answer,row,A,B,C,nextVal] <;> grind

theorem unique (miss : ∃ v, ¬ U v) (f : Fix U K) : K = answer U := by
  have h : ¬(U a ∧ U b ∧ U c ∧ U x ∧ U y ∧ U z ∧ U s) := by
    obtain ⟨v,n⟩ := miss
    cases v <;> grind
  have eq := And.intro (f a) (And.intro (f b) (And.intro (f c) (And.intro (f x) (And.intro (f y) (And.intro (f z) (f s))))))
  simp only [row] at eq
  funext v
  apply propext
  cases v <;> simp only [answer,A,B,C,nextVal] <;> grind

theorem properUnique (U : Part) (miss : ∃ v, ¬U v) :
    ∃ K, Repair.Kernel U (inGraph U) K ∧ ∀ L, Repair.Kernel U (inGraph U) L → L = K :=
  ⟨answer U,criterion.mpr (solution miss),fun _ k => unique miss (criterion.mp k)⟩
#print axioms properUnique
end Seven

namespace Seven
open V
theorem failure :
    (¬ ∃ K, Repair.Kernel (fun _ => True) (inGraph (fun _ => True)) K) ∧
    (∀ U : Part, (∃ v, ¬ U v) → ∃ K, Repair.Kernel U (inGraph U) K ∧
      ∀ L, Repair.Kernel U (inGraph U) L → L = K) ∧
    (∀ n, ¬Walk n s a) := by
  refine ⟨?_,properUnique,?_⟩
  · rintro ⟨K,k⟩
    apply noKernel
    refine ⟨K,?_,?_⟩
    · rintro i j ne hx hy ⟨l,r,n,d⟩
      exact k.independent i j ne hx hy ⟨l,r,n,d,fun _ _ => trivial⟩
    · intro i nx
      obtain ⟨w,kz,l,r,n,d,_⟩ := k.absorbs i trivial nx
      exact ⟨w,kz,l,r,n,d⟩
  · intro n w
    cases w with
    | step e _ => cases e
#print axioms failure
end Seven



namespace Repair
universe u v
variable {X : Type u} {C : Type v}
variable {E : Rel X} {c : X → C} {U S : Part X}

def APerfect (E : Rel X) (c : X → C) (U : Part X) :=
  ∀ S, sub S U → ∃ K, Kernel S (AP E c S) K
def Mono (E : Rel X) (c : X → C) (S : Part X) :=
  ∀ x y z w, S x → S y → S z → S w → E x y → E z w → c x = c z
-- Cut characterization of strong connectivity, including singleton graphs.
def Closed (E : Rel X) (U T : Part X) :=
  ∀ x y, T x → U y → E x y → T y
def Strong (E : Rel X) (U : Part X) :=
  ∀ T, sub T U → (∃ t, T t) → Closed E U T → sub U T
def Critical (E : Rel X) (c : X → C) (U : Part X) :=
  (¬∃ K, Kernel U (AP E c U) K) ∧
  ∀ T, sub T U → (∃ x, U x ∧ ¬T x) → ∃ K, Kernel T (AP E c T) K

theorem closedAP {T W : Part X} {x y : X} (cl : Closed E U T)
    (s : sub W U) (p : AP E c W x y) (tx : T x) :
    T y ∧ AP E c (fun v => W v ∧ T v) x y := by
  induction p with
  | one a b ne e =>
    have ty := cl _ _ tx (s _ b) e
    exact ⟨ty,.one ⟨a,tx⟩ ⟨b,ty⟩ ne e⟩
  | more a e d t ih =>
    obtain ⟨ty,q⟩ := ih (fun _ h => s _ h.1) (cl _ _ tx (s _ t.ends.1.1) e)
    exact ⟨ty,.more ⟨a,tx⟩ e d (q.up (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩))⟩

-- R consists of vertices outside L that cannot enter L. A path with
-- endpoints in R cannot escape through a change of source colour.
def Rest (E : Rel X) (c : X → C) (U L : Part X) : Part X :=
  fun x => U x ∧ ¬L x ∧ ¬∃ v, L v ∧ AP E c U x v

theorem inRest {L W : Part X} {x y : X} (s : sub W U) (p : AP E c W x y)
    (a : Rest E c U L x) (b : Rest E c U L y) :
    AP E c (fun v => W v ∧ Rest E c U L v) x y := by
  induction p with
  | one hx hy n e => exact .one ⟨hx,a⟩ ⟨hy,b⟩ n e
  | @more T x z y hx e d t ih =>
    have uz := s _ t.ends.1.1
    have zR : Rest E c U L z := by
      refine ⟨uz,fun lz => a.2.2 ⟨z,lz,.one a.1 uz t.ends.1.2.symm e⟩,?_⟩
      rintro ⟨v,lv,q⟩
      apply a.2.2
      refine ⟨v,lv,?_⟩
      rcases q.avoid x (fun eq => a.2.1 (eq ▸ lv)) with r|r
      · exact .more a.1 e d r
      · exact r
    have r := ih (fun _ h => s _ h.1) zR b
    exact .more ⟨hx,a⟩ e d (r.up (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩))

theorem restrictedSix (f : Critical E c U) : Strong E U := by
  classical
  rintro T subT ⟨t,ht⟩ cl u hu
  apply Classical.byContradiction
  intro miss
  obtain ⟨L,k⟩ := f.2 T subT ⟨u,hu,miss⟩
  let R := Rest E c U L
  have dis (x : X) (tx : T x) (r : R x) : False := by
    obtain ⟨v,lv,p⟩ := k.absorbs x tx r.2.1
    exact r.2.2 ⟨v,lv,p.up subT⟩
  have subR : sub R U := fun _ h => h.1
  obtain ⟨M,m⟩ := f.2 R subR ⟨t,subT _ ht,dis t ht⟩
  apply f.1
  refine ⟨fun x => L x ∨ M x,?_,?_,?_⟩
  · rintro x (a|b)
    · exact subT _ (k.inside _ a)
    · exact subR _ (m.inside _ b)
  · rintro x y ne (lx|mx) (ly|my) p
    · have q := closedAP cl (fun _ h => h) p (k.inside _ lx)
      exact k.independent _ _ ne lx ly (q.2.up (fun _ h => h.2))
    · exact dis y (closedAP cl (fun _ h => h) p (k.inside _ lx)).1 (m.inside _ my)
    · exact (m.inside _ mx).2.2 ⟨y,ly,p⟩
    · have q := inRest (fun _ h => h) p (m.inside _ mx) (m.inside _ my)
      exact m.independent _ _ ne mx my (q.up (fun _ h => h.2))
  · intro x hx n
    by_cases ex : ∃ v, L v ∧ AP E c U x v
    · obtain ⟨v,lv,p⟩ := ex
      exact ⟨v,.inl lv,p⟩
    · obtain ⟨v,mv,p⟩ := m.absorbs x ⟨hx,fun a => n (.inl a),ex⟩ (fun a => n (.inr a))
      exact ⟨v,.inr mv,p.up subR⟩

-- With no alternating cycle, a critical graph consists entirely of
-- sinks of Change. Restricted Lemma 6 then propagates one colour.
theorem restrictedSeven (l : List X) (fin : Covered U l) (no : NoAltCycle E c U)
    (f : Critical E c U) : Mono E c U := by
  classical
  let S : Part X := fun x => U x ∧ ∀ y, U y → ¬Change E c x y
  have allS : sub U S := by
    intro a ua
    apply Classical.byContradiction
    intro na
    have s : sub S U := fun _ h => h.1
    obtain ⟨K,k⟩ := f.2 S s ⟨a,ua,na⟩
    apply f.1
    refine ⟨K,fun _ h => s _ (k.inside _ h),?_,?_⟩
    · intro x y ne kx ky p
      cases p with
      | one _ _ _ e => exact k.independent _ _ ne kx ky (.one (k.inside _ kx) (k.inside _ ky) ne e)
      | more _ e d t => exact (k.inside _ kx).2 _ t.ends.1.1 ⟨e,d⟩
    · intro x ux nx
      apply Classical.byContradiction
      intro bad
      obtain ⟨z,r,last⟩ := finiteSink l fin no (Rest E c U K) (fun _ h => h.1)
        ⟨x,ux,nx,bad⟩
      have sz : S z := by
        refine ⟨r.1,?_⟩
        intro w uw e
        apply last w _ e
        refine ⟨uw,fun kw => r.2.2 ⟨w,kw,.one r.1 uw (fun eq => r.2.1 (eq ▸ kw)) e.1⟩,?_⟩
        rintro ⟨v,kv,t⟩
        apply r.2.2
        refine ⟨v,kv,?_⟩
        rcases t.avoid z (fun eq => r.2.1 (eq ▸ kv)) with q|q
        · exact .more r.1 e.1 e.2 q
        · exact q
      obtain ⟨v,kv,t⟩ := k.absorbs z sz r.2.1
      exact r.2.2 ⟨v,kv,t.up s⟩
  intro x _ z _ ux _ uz _ _ _
  let T : Part X := fun w => U w ∧ c x = c w
  refine (restrictedSix f T (fun _ h => h.1) ⟨x,ux,rfl⟩ ?_ z uz).2
  intro i j a b e
  exact ⟨b,a.2.trans (Classical.byContradiction fun ne => (allS _ a.1).2 _ b ⟨e,ne⟩)⟩

theorem reduceMono {K : Part X} (mono : Mono E c S) :
    Kernel S (AP E c S) K ↔ Kernel S E K := by
  have only {x y : X} (p : AP E c S x y) : E x y := by
    cases p with
    | one _ _ _ e => exact e
    | more u e d t =>
      cases t with
      | one a b _ h => exact (d (mono _ _ _ _ u a.1 a.1 b.1 e h)).elim
      | more a h _ r => exact (d (mono _ _ _ _ u a.1 a.1 r.ends.1.1.1 e h)).elim
  constructor
  · intro k
    refine ⟨k.inside,?_,?_⟩
    · exact fun _ _ n a b e => k.independent _ _ n a b (.one (k.inside _ a) (k.inside _ b) n e)
    · intro x h n
      obtain ⟨v,kv,p⟩ := k.absorbs x h n
      exact ⟨v,kv,only p⟩
  · intro k
    refine ⟨k.inside,fun _ _ n a b p => k.independent _ _ n a b (only p),?_⟩
    intro x h n
    obtain ⟨v,kv,e⟩ := k.absorbs x h n
    exact ⟨v,kv,.one h (k.inside _ kv) (fun eq => n (eq ▸ kv)) e⟩

theorem minimalFailure (l : List X) (fin : Covered U l) (bad : ¬∃ K, Kernel U (AP E c U) K) :
    ∃ T, sub T U ∧ Critical E c T := by
  classical
  have go : ∀ n : Nat, ∀ L : List X, L.length ≤ n → ∀ S, Covered S L →
      (¬∃ K, Kernel S (AP E c S) K) → ∃ T, sub T S ∧ Critical E c T := by
    intro n
    induction n with
    | zero =>
      intro L len S cov b
      have empty (x : X) (sx : S x) : False := by
        have z := List.length_pos_of_mem (cov x sx)
        omega
      exact (b ⟨S,fun _ h => h,fun x _ _ sx => (empty _ sx).elim,
        fun _ h => (empty _ h).elim⟩).elim
    | succ n ih =>
      intro L len S cov b
      by_cases ex : ∃ W, sub W S ∧ (∃ x, S x ∧ ¬ W x) ∧ ¬∃ K, Kernel W (AP E c W) K
      · obtain ⟨W,s,⟨x,sx,nx⟩,bw⟩ := ex
        obtain ⟨T,t,h⟩ := ih (L.erase x)
          (by rw [List.length_erase_of_mem (cov _ sx)]; omega)
          W (fun v w => (List.mem_erase_of_ne (fun e : v=x => nx (e ▸ w))).mpr
            (cov _ (s _ w))) bw
        exact ⟨T,fun _ r => s _ (t _ r),h⟩
      · exact ⟨S,fun _ h => h,b,fun W s p => Classical.byContradiction
          (fun bw => ex ⟨W,s,p,bw⟩)⟩
  exact go l.length l (Nat.le_refl _) U fin bad

theorem repairedFour (l : List X) (fin : Covered U l) (no : NoAltCycle E c U) :
    APerfect E c U ↔ ∀ T, sub T U → Strong E T → Mono E c T → Perfect E T := by
  constructor
  · intro a T t _ mono W s
    obtain ⟨K,k⟩ := a W (fun _ h => t _ (s _ h))
    have m : Mono E c W := fun x y z w u v r p =>
      mono x y z w (s x u) (s y v) (s z r) (s w p)
    exact ⟨K,(reduceMono m).mp k⟩
  · intro tests W s
    apply Classical.byContradiction
    intro bad
    obtain ⟨T,t,f⟩ := minimalFailure l (fun i h => fin _ (s i h)) bad
    have subT : sub T U := fun _ h => s _ (t _ h)
    have m := restrictedSeven l (fun _ h => fin _ (subT _ h))
      (fun i j e p => no i j e (p.up subT)) f
    obtain ⟨K,k⟩ := tests T subT (restrictedSix f) m T (fun _ h => h)
    exact f.1 ⟨K,(reduceMono m).mpr k⟩

theorem repairedThree (l : List X) (fin : Covered U l) (colourSet : C) :
    Perfect E U ↔ ∀ f : X → C, NoAltCycle E f U → APerfect E f U := by
  constructor
  · exact fun p _ no => finiteRepair l fin p no
  · intro h S s
    obtain ⟨K,k⟩ := h (fun _ => colourSet) (fun _ _ e _ => e.2 rfl) S s
    exact ⟨K,(reduceMono (fun _ _ _ _ _ _ _ _ _ _ => rfl)).mp k⟩

#print axioms restrictedSix
#print axioms restrictedSeven
#print axioms repairedFour
#print axioms repairedThree
end Repair



open Repair Family
namespace Deletion
set_option maxHeartbeats 4000000
def p (d : V) (i : T) : V := (d.1,d.2+i)
def w (d : V) (i : T) := jump (p d i)
def U (d : V) : Part V := fun x => x ≠ d
def extra (m : Mask) (d : V) :=
  ¬leftSide (p d 5) ∧ m d.1 (slot (p d 5).2) = true
abbrev R (m : Mask) (d : V) := P m (U d)
def pair (d : V) (i k : T) : Part V := fun x => x=p d i ∨ x=w d k
variable {d x y : V} {i j k : T} {m : Mask} {K : Part V}

theorem one : ∀ b : B, b+1 ≠ b ∧ b+2 ≠ b ∧ b+2 ≠ b+1 ∧
    b ≠ b+1+1 ∧ b+2+1=b := by decide

theorem pinj (e : p d i = p d j) : i = j := by
  have h := congrArg Prod.snd e
  exact (show ∀ a i j : T, a+i=a+j → i=j from by decide) d.2 i j h

theorem winj (e : w d i = w d j) : i = j := by
  have h := congrArg Prod.snd e
  exact (show ∀ a i j : T, a+i+3=a+j+3 → i=j from by decide) d.2 i j h

theorem pw : p d i ≠ w d k :=
  fun eq => (one d.1).1 (congrArg Prod.fst eq.symm)
theorem pu (h : i ≠ 0) : U d (p d i) :=
  fun eq => h (pinj (d:=d) (i:=i) (j:=0) (by simpa [p] using congrArg Prod.snd eq))
theorem wu : U d (w d i) := fun e => (one d.1).1 (congrArg Prod.fst e)
theorem locs (d x : V) :
    (∃ t, x = p d t) ∨ (∃ t, x = w d t) ∨ x.1=d.1+2 := by
  have tri : ∀ a b : B, b=a ∨ b=a+1 ∨ b=a+2 := by decide
  have diff : ∀ a b : T, b=a+(b-a) ∧ b=a+(b-a-3)+3 := by decide
  rcases tri d.1 x.1 with e|e|e
  · exact .inl ⟨x.2-d.2,Prod.ext e (diff _ _).1⟩
  · exact .inr (.inl ⟨x.2-d.2-3,Prod.ext e (diff _ _).2⟩)
  · exact .inr (.inr e)

theorem intact (h : x.1 ≠ d.1) : Full (U d) x.1 :=
  fun _ he => by have hh := congrArg Prod.fst he; exact h hh
theorem BB (ne : i ≠ j) : R m d (w d i) (w d j) :=
  reach (intact (x:=w d i) (one d.1).1) wu (fun e => ne (winj e)) (.inl rfl)
theorem BC (e : y.1=d.1+2) : R m d (w d i) y := by
  have n : y.1 ≠ d.1+1 := by rw [e]; exact (one d.1).2.2.1
  refine reach (intact (x:=w d i) (one d.1).1) ?_
    (fun eq => n (congrArg Prod.fst eq.symm)) (.inr ?_)
  · intro eq
    exact (one d.1).2.1 (e.symm.trans (congrArg Prod.fst eq))
  · exact e.trans ((show ∀ a : B, a+2=a+1+1 from by decide) d.1)
theorem CP (e : x.1=d.1+2) (hi : i ≠ 0) : R m d x (p d i) := by
  have n : x.1 ≠ d.1 := e ▸ (one d.1).2.1
  exact reach (intact n) (pu hi) (fun eq => n (show x.1=(p d i).1 from congrArg Prod.fst eq))
    (.inr (by rw [e];exact (one d.1).2.2.2.2.symm))
theorem noBP : ¬ R m d (w d k) (p d i) := by
  intro h
  exact (scope h).elim (Ne.symm (one d.1).1) (fun m => (one d.1).2.2.2.1 m.1)

-- A crossing to w_k must start at p_k. The chain cannot wrap past the hole.
theorem bound {S : Part V} (subU : sub S (U d)) (r : P m S x (w d k)) :
    ∀ i, x=p d i → i ≤ k := by
  generalize eq : w d k = v at r
  induction r with
  | one _ _ _ e =>
    intro i a
    rw [a,←eq] at e
    rcases e with e|e|⟨_,_,e⟩
    · exact ((one d.1).1 (congrArg Prod.fst e)).elim
    · have h : k=i := winj e; rw [h]; exact Fin.le_refl _
    · exact ((one d.1).1 (congrArg Prod.fst e)).elim
  | @more S u v z a e h r ih =>
    intro i ueq
    have ev : v=p d (i+1) := by
      rw [changing e h,ueq]
      exact Prod.ext rfl ((show ∀ t i : T, t+i+1=t+(i+1) from by decide) _ _)
    have nz : i+1 ≠ 0 := by
      intro zero
      have hv := subU v r.ends.1.1
      rw [ev,zero] at hv
      exact hv (by simp [p])
    have lo : ∀ t : T, t+1 ≠ 0 → t ≤ t+1 := by decide
    have h1 := lo i nz
    have h2 := ih (fun _ h => subU _ h.1) eq _ ev
    exact Fin.le_trans h1 h2

-- A forward step may be prepended, trimming to a suffix if necessary.
theorem prepend (hx : U d x) (hz : U d y) (step : y=rot x) {v : V} (ne : x ≠ v)
    (t : y=v ∨ R m d y v) : R m d x v := by
  have e : edge m x y := .inl step
  rcases t with rfl|r
  · exact .one hx hz ne e
  · have diff : ∀ b : B, ∀ q : T, col (b,q) ≠ col (rot (b,q)) := by decide
    rcases r.avoid x ne.symm with a|a
    · exact .more hx e (by rw [step];exact diff x.1 x.2) a
    · exact a

-- Propagate reachability backwards along the retained chain.
theorem back (hi : i ≠ 0) (ij : i ≤ j) (hit : p d j = y ∨ R m d (p d j) y) :
    p d i = y ∨ R m d (p d i) y := by
  have go : ∀ n : Nat, ∀ t : T, t ≠ 0 → t ≤ j → j.val ≤ t.val+n →
      p d t=y ∨ R m d (p d t) y := by
    intro n
    induction n with
    | zero =>
      intro t _ le diff
      have eq : t=j := Fin.ext (Nat.le_antisymm le (by simpa using diff))
      rw [eq]; exact hit
    | succ n ih =>
      intro t ht le diff
      by_cases eq : t=j
      · rw [eq]; exact hit
      by_cases f : p d t = y
      · exact .inl f
      have inc : ∀ t j : T, t ≤ j → t ≠ j → t+1 ≠ 0 ∧ t+1 ≤ j ∧
          (t+1 : T).val = t.val+1 := by decide
      obtain ⟨nz,le',val⟩ := inc t j le eq
      have r := ih (t+1) nz le' (by omega)
      refine .inr (prepend (pu ht) (pu nz) ?_ f r)
      exact Prod.ext rfl ((show ∀ a i : T, a+(i+1)=a+i+1 from by decide) _ _)
  exact go j.val i hi ij (by omega)

theorem forward (hi : i ≠ 0) (ij : i < j) : R m d (p d i) (p d j) := by
  exact (back (m:=m) (d:=d) hi (Fin.le_of_lt ij) (.inl rfl)).resolve_left
    (fun e => (Fin.ne_of_lt ij) (pinj e))
theorem crossPath (hi : i ≠ 0) (ik : i ≤ k) : R m d (p d i) (w d k) := by
  have hk : k ≠ 0 := (show ∀ i k : T, i ≠ 0 → i ≤ k → k ≠ 0 from by decide) i k hi ik
  exact (back (d:=d) (m:=m) hi ik (.inr (.one (pu hk) wu pw (.inr (.inl rfl))))).resolve_left pw

theorem lastReturn (r : R m d (p d 5) (p d i)) : i=2 ∧ extra m d := by
  have hole : rot (p d 5) = d := Prod.ext rfl ((show ∀ t : T, t+5+1=t from by decide) _)
  have shift : chord (p d 5) = p d 2 :=
    Prod.ext rfl ((show ∀ t : T, t+5+3=t+2 from by decide) _)
  cases r with
  | one _ hi _ e =>
    rcases e with e|e|⟨a,b,e⟩
    · exact (hi (e.trans hole)).elim
    · exact (pw (k:=5) e).elim
    · exact ⟨pinj (e.trans shift),a,b⟩
  | more _ e h t => exact (t.ends.1.1 ((changing e h).trans hole)).elim

def Valid (m : Mask) (d : V) (i k : T) :=
  k<i ∧ (i=5 ∨ (i=2 ∧ extra m d))

theorem classify (ker : Kernel (U d) (R m d) K) :
    ∃ i k, Valid m d i k ∧ K = pair d i k := by
  classical
  have hasB : ∃ k, K (w d k) := by
    apply Classical.byContradiction
    intro none
    obtain ⟨v,kv,r⟩ := ker.absorbs (w d 0) wu (fun z => none ⟨0,z⟩)
    have vc : v.1=d.1+2 := by
      rcases locs d v with ⟨i,rfl⟩|⟨k,rfl⟩|c
      · exact (noBP r).elim
      · exact (none ⟨k,kv⟩).elim
      · exact c
    have absent (i : T) (ki : K (p d i)) : False := by
      have n : i ≠ 0 := fun e => ker.inside _ ki (by rw [e]; simp [p])
      have ne : v ≠ p d i := fun eq =>
        (one d.1).2.1 (vc.symm.trans (by have q := congrArg Prod.fst eq; exact q))
      exact ker.independent _ _ ne kv ki (CP vc n)
    obtain ⟨z,kz,t⟩ := ker.absorbs (p d 1) (pu (by decide)) (absent 1)
    rcases locs d z with ⟨i,rfl⟩|⟨j,rfl⟩|zC
    · exact absent _ kz
    · exact none ⟨j,kz⟩
    · exact (scope t).elim (fun h => (one d.1).2.1 (zC.symm.trans h))
        (fun h => (one d.1).2.2.1 (zC.symm.trans h.1))
  obtain ⟨k,kw⟩ := hasB
  have noC (v : V) (c : v.1=d.1+2) (kv : K v) : False := by
    have ne : w d k ≠ v := fun e => (one d.1).2.2.1 (c.symm.trans (congrArg Prod.fst e.symm))
    exact ker.independent _ _ ne kw kv (BC c)
  have hasP : ∃ i, K (p d i) := by
    let v : V := (d.1+2,0)
    have uv : U d v := by intro e; have h := congrArg Prod.fst e; exact (one d.1).2.1 h
    obtain ⟨z,kz,r⟩ := ker.absorbs v uv (noC v rfl)
    rcases locs d z with ⟨t,rfl⟩|⟨j,rfl⟩|c
    · exact ⟨t,kz⟩
    · exact (scope r).elim (fun h => (one d.1).2.2.1 h.symm |>.elim)
        (fun h => ((one d.1).1 (h.1.trans (one d.1).2.2.2.2)).elim)
    · exact (noC _ c kz).elim
  obtain ⟨i,ki⟩ := hasP
  have hi : i ≠ 0 := fun e => ker.inside _ ki (by rw [e]; simp [p])
  have ik : k<i := by
    by_cases h : k<i
    · exact h
    have le := (show ∀ i j : T, ¬j<i → i≤j from by decide) i k h
    exact (ker.independent _ _ pw ki kw (crossPath hi le)).elim
  have eq : K = pair d i k := by
    funext v
    apply propext
    constructor
    · intro kv
      rcases locs d v with ⟨j,rfl⟩|⟨t,rfl⟩|c
      · have hj : j ≠ 0 := fun e => ker.inside _ kv (by rw [e]; simp [p])
        have tri : ∀ i j : T, i=j ∨ i<j ∨ j<i := by decide
        rcases tri i j with e|h|h
        · exact .inl (by rw [e])
        · exact (ker.independent _ _ (fun e => Fin.ne_of_lt h (pinj e)) ki kv (forward hi h)).elim
        · exact (ker.independent _ _ (fun e => Fin.ne_of_lt h (pinj e)) kv ki (forward hj h)).elim
      · by_cases h : t=k
        · exact .inr (by rw [h])
        · exact (ker.independent _ _ (fun e => h (winj e)) kv kw (BB h)).elim
      · exact (noC _ c kv).elim
    · rintro (rfl|rfl) <;> assumption
  refine ⟨i,k,⟨ik,?_⟩,eq⟩
  by_cases last : i=5
  · exact .inl last
  subst K
  have nk : ¬pair d i k (p d 5) := fun t => t.elim (fun e => last (pinj e.symm)) pw
  obtain ⟨v,hv,r⟩ := ker.absorbs _ (pu (by decide)) nk
  rcases hv with rfl|rfl
  · exact .inr (lastReturn r)
  · exact ((show ∀ i k : T, k<i → ¬ (5:T) ≤ k from by decide) i k ik
      (bound (fun _ h => h) r 5 rfl)).elim

theorem construct (ok : Valid m d i k) :
    Kernel (U d) (R m d) (pair d i k) := by
  have nz := (show ∀ i k : T, k<i → i ≠ 0 from by decide) _ _ ok.1
  refine ⟨?_,?_,?_⟩
  · rintro v (rfl|rfl)
    · exact pu nz
    · exact wu
  · rintro u v ne (rfl|rfl) (rfl|rfl) r
    · exact ne rfl
    · exact (show ∀ i k : T, k<i → ¬i≤k from by decide) i k ok.1
        (bound (fun _ h => h) r i rfl)
    · exact noBP r
    · exact ne rfl
  · intro u hu nk
    rcases locs d u with ⟨j,rfl⟩|⟨t,rfl⟩|c
    · have hj : j ≠ 0 := fun e => hu (by rw [e]; simp [p])
      refine ⟨p d i,.inl rfl,?_⟩
      rcases ok.2 with rfl|⟨rfl,h⟩
      · have jn : j ≠ 5 := fun e => nk (.inl (by rw [e]))
        exact forward hj ((show ∀ j : T, j ≠ 5 → j<5 from by decide) j jn)
      · have jumpBack : R m d (p d 5) (p d 2) := by
          refine .one (pu (by decide)) (pu (by decide))
            (fun e => (show (5:T) ≠ 2 from by decide) (pinj e)) (.inr (.inr ⟨h.1,h.2,?_⟩))
          exact Prod.ext rfl ((show ∀ t : T, t+2=t+5+3 from by decide) _)
        exact (back hj ((show ∀ t : T, t≤5 from by decide) j) (.inr jumpBack)).resolve_left
          (fun e => nk (.inl e))
    · exact ⟨w d k,.inr rfl,BB (fun e => nk (.inr (by rw [e])))⟩
    · exact ⟨p d i,.inl rfl,CP c nz⟩

-- Entries 0..4 use p_5 and entries 5..6 use p_2.
open Classical in
noncomputable def count (m : Mask) (d : V) := if extra m d then 7 else 5
def sel (n : Nat) : T := if n<5 then 5 else 2
def target (n : Nat) : T := Fin.ofNat 6 (n%5)
def choice (d : V) (n : Nat) := pair d (sel n) (target n)
theorem decode : ∀ i k : Fin 7, sel i.val = sel k.val →
    target i.val = target k.val → i=k := by decide +kernel

theorem exactCount (m : Mask) (d : V) :
    ∃ f : Fin (count m d) → Part V, Function.Injective f ∧
      ∀ K, Kernel (U d) (R m d) K ↔ ∃ n, f n = K := by
  classical
  have bound7 : count m d ≤ 7 := by unfold count; split <;> decide
  refine ⟨fun n => choice d n.val,?_,?_⟩
  · intro a b e
    change choice d a.val = choice d b.val at e
    have l : choice d b.val (p d (sel a.val)) := e ▸ (show choice d a.val (p d (sel a.val)) from .inl rfl)
    have r : choice d b.val (w d (target a.val)) := e ▸ (show choice d a.val (w d (target a.val)) from .inr rfl)
    have e1 := pinj (l.resolve_right pw)
    have e2 := winj (r.resolve_left (Ne.symm pw))
    have v := decode ⟨a.val,by omega⟩ ⟨b.val,by omega⟩ e1 e2
    exact Fin.ext (congrArg (fun z : Fin 7 => z.val) v)
  · intro K
    constructor
    · intro h
      obtain ⟨i,k,⟨lt,v⟩,rfl⟩ := classify h
      rcases v with eq|⟨eq,ex⟩
      · subst i
        have check : ∀ k : T, k<5 → k.val<5 ∧ sel k.val=5 ∧ target k.val=k := by decide
        obtain ⟨a,b,c⟩ := check k lt
        have lo : 5 ≤ count m d := by unfold count; split <;> decide
        refine ⟨⟨k.val,by omega⟩,?_⟩
        change pair d (sel k.val) (target k.val) = _
        rw [b,c]
      · subst i
        have check : ∀ k : T, k<2 → k.val+5<7 ∧ sel (k.val+5)=2 ∧ target (k.val+5)=k := by decide
        obtain ⟨a,b,c⟩ := check k lt
        have eq : count m d=7 := by simp [count,ex]
        refine ⟨⟨k.val+5,by omega⟩,?_⟩
        change pair d (sel (k.val+5)) (target (k.val+5)) = _
        rw [b,c]
    · rintro ⟨n,rfl⟩
      apply construct
      have test : ∀ n : Fin 7, target n.val < sel n.val ∧
          (sel n.val = 5 ∨ (sel n.val = 2 ∧ 5 ≤ n.val)) := by decide
      obtain ⟨a,b⟩ := test ⟨n.val,by omega⟩
      refine ⟨a,b.imp_right (fun h => ⟨h.1,?_⟩)⟩
      apply Classical.byContradiction
      intro e
      have v : count m d = 5 := by simp [count,e]
      have z : 5 ≤ n.val := h.2
      omega

#print axioms classify
#print axioms construct
#print axioms exactCount
end Deletion
