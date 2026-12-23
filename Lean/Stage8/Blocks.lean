import Multi

/- Work on reachability, *after* computing paths in the full graph.
   A mask restricts which vertices participate as endpoints. -/
namespace Stretch.Blocks
open Fibre
abbrev Rel (V : Type) := V → V → Prop
variable {V W : Type} {R : Rel V} {T : Rel W} {f : W → V} {A K : V → Prop}
  {J P : W → Prop} {i j : V}

def Hit (R : Rel V) (x : V) (K : V → Prop) := ∃ y, K y ∧ R x y
structure On (R : Rel V) (A K : V → Prop) : Prop where
  inside : ∀ x, K x → A x
  indep : ∀ x y, K x → K y → ¬R x y
  abs : ∀ x, A x → ¬K x → Hit R x K

def All (R : Rel V) (K : V → Prop) := On R (fun _ => True) K

theorem interpretation (G : Graph V) (r : Rule) (K : V → Prop) :
    All (Reach G r) K ↔ Kernel G r K :=
  ⟨fun h => ⟨h.indep,fun x => h.abs x trivial⟩,
   fun h => ⟨fun _ _ => trivial,h.independent,fun x _ => h.absorbs x⟩⟩

def slice (f : W → V) (J : W → Prop) (i : V) (x : W) := J x ∧ f x = i
def Local (T : Rel W) (f : W → V) (i : V) := On T (fun x => f x = i)
def Valid (T : Rel W) (f : W → V) (J : W → Prop) :=
  ∀ i, imageK f J i → Local T f i (slice f J i)

-- Uniform at the source only. Different possible targets in one block
-- need not have identical incoming neighbourhoods.
def Rows (T : Rel W) (f : W → V) :=
  ∀ a x y, f a = f x → f x ≠ f y → T x y → T a y

-- A local kernel, taken collectively, must send the correct absorption
-- signal to each outside vertex.
def Signal (R : Rel V) (T : Rel W) (f : W → V) :=
  ∀ x j P, f x ≠ j → Local T f j P → (Hit T x P ↔ R (f x) j)

def Law (R : Rel V) (T : Rel W) (f : W → V) :=
  ∀ (A : V → Prop) (J : W → Prop),
    On T (fun x => A (f x)) J ↔ On R A (imageK f J) ∧ Valid T f J

-- This suffices even when the rows are not uniform.
def Internal (T : Rel W) (f : W → V) :=
  ∀ (A : V → Prop) (J : W → Prop), On T (fun x => A (f x)) J → Valid T f J

theorem rows_internal (row : Rows T f) : Internal T f := by
  intro A J k i sel
  obtain ⟨a,ka,fa⟩ := sel
  refine ⟨fun _ h => h.2,fun _ _ m n => k.indep _ _ m.1 n.1,?_⟩
  intro x hx no
  have act : A (f x) := (fa.trans hx.symm) ▸ k.inside a ka
  obtain ⟨y,jy,e⟩ := k.abs x act (fun jx => no ⟨jx,hx⟩)
  by_cases fy : f y = i
  · exact ⟨y,⟨jy,fy⟩,e⟩
  · exact False.elim (k.indep a y ka jy (row a x y (fa.trans hx.symm)
      (fun h => fy (h.symm.trans hx)) e))

theorem transfer (onto : ∀ i, ∃ x, f x = i) (irr : ∀ i, ¬R i i) (inside : Internal T f) (sig : Signal R T f) :
    Law R T f := by
  intro A J
  constructor
  · intro k
    have loc := inside A J k
    refine ⟨⟨?_,?_,?_⟩,loc⟩
    · rintro _ ⟨a,m,rfl⟩
      exact k.inside _ m
    · rintro _ j ⟨a,m,rfl⟩ v r
      have ne : f a ≠ j := fun e => irr _ (e ▸ r)
      obtain ⟨b,n,t⟩ := (sig a j _ ne (loc j v)).mpr r
      exact k.indep a b m n.1 t
    · intro i ai ni
      -- This direction needs the block to be nonempty.
      obtain ⟨x,hx⟩ := onto i
      subst i
      obtain ⟨y,n,t⟩ := k.abs x ai (fun m => ni ⟨x,m,rfl⟩)
      have v : imageK f J (f y) := ⟨y,n,rfl⟩
      exact ⟨_,v,(sig x _ _ (fun e => ni ⟨y,n,e.symm⟩) (loc _ v)).mp ⟨y,⟨n,rfl⟩,t⟩⟩
  · rintro ⟨k,loc⟩
    refine ⟨fun x m => k.inside _ ⟨x,m,rfl⟩,?_,?_⟩
    · intro x y m n t
      have a : imageK f J (f x) := ⟨x,m,rfl⟩
      have b : imageK f J (f y) := ⟨y,n,rfl⟩
      by_cases e : f x = f y
      · exact (loc _ a).indep x y ⟨m,rfl⟩ ⟨n,e.symm⟩ t
      · exact k.indep _ _ a b ((sig x _ _ e (loc _ b)).mp ⟨y,⟨n,rfl⟩,t⟩)
    · intro x hx nx
      by_cases a : imageK f J (f x)
      · obtain ⟨y,n,t⟩ := (loc _ a).abs x rfl (fun i => nx i.1)
        exact ⟨y,n.1,t⟩
      · obtain ⟨j,b,r⟩ := k.abs _ hx a
        obtain ⟨y,n,t⟩ := (sig x j _ (fun e => a (e.symm ▸ b)) (loc _ b)).mpr r
        exact ⟨y,n.1,t⟩

theorem Local.nonempty (onto : ∀ i, ∃ x, f x = i) (l : Local T f j P) : ∃ x, P x := by
  obtain ⟨x,e⟩ := onto j
  by_cases m : P x
  · exact ⟨x,m⟩
  · obtain ⟨y,n,_⟩ := l.abs x e m
    exact ⟨y,n⟩

-- Restrict the test to two blocks, selecting just a local kernel in the second.
def PairTest (R : Rel V) (T : Rel W) (f : W → V) :=
  ∀ i j P, i ≠ j → Local T f j P →
    (On T (fun x => f x = i ∨ f x = j) P ↔ R i j)

theorem pairs (onto : ∀ i, ∃ x, f x = i) (irr : ∀ i, ¬ R i i)
    (law : Law R T f) : PairTest R T f := by
  intro i j P ne h
  have im : imageK f P = fun x => x = j := by
    obtain ⟨a,m⟩ := Local.nonempty onto h
    funext x
    exact propext ⟨fun ⟨b,k,e⟩ => e.symm.trans (h.inside b k),
       fun e => ⟨a,m,(h.inside a m).trans e.symm⟩⟩
  have valid : Valid T f P := by
    intro t mt
    rw [im] at mt
    change t = j at mt
    subst t
    have eq : slice f P j = P := by
      funext x
      exact propext ⟨fun m => m.1,fun m => ⟨m,h.inside x m⟩⟩
    rwa [eq]
  rw [law (fun x => x = i ∨ x = j) P,im]
  constructor
  · rintro ⟨k,_⟩
    obtain ⟨y,e,r⟩ := k.abs i (.inl rfl) ne
    exact (show y = j from e) ▸ r
  · intro r
    refine ⟨⟨fun _ e => .inr e,?_,?_⟩,valid⟩
    · intro x y a b
      change x = j at a
      change y = j at b
      rw [a,b]; exact irr j
    · rintro x (a|a) n
      · exact ⟨j,rfl,a.symm ▸ r⟩
      · exact False.elim (n a)

theorem pair_signal (row : Rows T f) (pair : PairTest R T f) : Signal R T f := by
  intro x j P ne h
  rw [← pair _ _ P ne h]
  constructor
  · rintro ⟨y,m,e⟩
    refine ⟨fun _ k => .inr (h.inside _ k),h.indep,?_⟩
    rintro b (a|a) n
    · exact ⟨y,m,row b x y a (fun eq => ne (eq.trans (h.inside y m))) e⟩
    · exact h.abs b a n
  · exact fun k => k.abs x (.inl rfl) (fun m => ne (h.inside x m))

theorem two_block_criterion (onto : ∀ i, ∃ x, f x = i) (irr : ∀ i, ¬ R i i)
    (row : Rows T f) : Law R T f ↔ PairTest R T f :=
  ⟨pairs onto irr,fun p => transfer onto irr (rows_internal row) (pair_signal row p)⟩

theorem complete_cross (onto : ∀ i, ∃ x, f x = i) (irr : ∀ i, ¬ R i i)
    (e : ∀ x y, f x ≠ f y → (T x y ↔ R (f x) (f y))) : Law R T f := by
  have row : Rows T f := by
    intro a x y ax ne h
    apply (e a y (by rwa [ax])).mpr
    rw [ax]
    exact (e x y ne).mp h
  apply transfer onto irr (rows_internal row)
  intro x j P ne h
  constructor
  · rintro ⟨y,m,t⟩
    have fy := h.inside y m
    change f y = j at fy
    exact fy ▸ (e x y (by rwa [fy])).mp t
  · intro r
    obtain ⟨y,m⟩ := Local.nonempty onto h
    have fy : f y = j := h.inside y m
    exact ⟨y,m,(e x y (by rwa [fy])).mpr (by rwa [fy])⟩

-- Exact transformation for every irreflexive relation, using singleton blocks.
theorem identifiable (irr : ∀ i, ¬ R i i) {Q : Rel V} (iq : ∀ i, ¬ Q i i)
    (same : ∀ A K, On R A K ↔ On Q A K) : R = Q := by
  have test (T : Rel V) (t : ∀ i, ¬ T i i) (i j : V) (ne : i ≠ j) :
      On T (fun x => x = i ∨ x = j) (fun x => x = j) ↔ T i j := by
    constructor
    · intro k
      obtain ⟨y,m,e⟩ := k.abs i (.inl rfl) ne
      exact (show y = j from m) ▸ e
    · intro e
      refine ⟨fun _ m => .inr m,?_,?_⟩
      · rintro _ _ rfl rfl
        exact t _
      · rintro _ (rfl|rfl) n
        · exact ⟨_,rfl,e⟩
        · exact False.elim (n rfl)
  funext i j
  apply propext
  by_cases ne : i = j
  · subst j
    simp [irr,iq]
  · rw [← test R irr i j ne,← test Q iq i j ne,same]
end Stretch.Blocks
