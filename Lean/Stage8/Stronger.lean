import Results

/- Run with lake env lean Stronger.lean in the Stage8 project. -/
namespace PeerReview
open Stretch Amp Chain Sum

variable {X Y : Type} {G H : Graph X} {h : Nat}
theorem parityRun {x y : X} {l p q} {f : X → Bool}
    (proper : ∀ x y c, G x y c → f x ≠ f y)
    (r : Run G AnyTurn p x l y q) : (f x = f y ↔ l.length % 2 = 0) := by
  induction r with
  | nil => simp
  | @step a b c _ l z _ e _ _ ih =>
    have d := proper _ _ _ e
    simp only [List.length_cons]
    cases u : f a <;> cases v : f b <;> cases w : f z <;>
      simp [u,v,w] at d ih ⊢ <;> omega

theorem exactParity (shape : Shape G h) : Bipartite G ↔ h % 2 = 0 := by
  refine ⟨?_,shape.bipartite⟩
  rintro ⟨f,p⟩
  obtain ⟨x,l,q,r,_,rfl,_⟩ := shape.existsCycle
  exact (parityRun p r).mp rfl

theorem disjointGrid (loc : Locality G H h) :
    ∃ S T : List X, S.Nodup ∧ T.Nodup ∧ S.length = 2*h-3 ∧ T.length = h-1 ∧
      (∀ x ∈ S, x ∉ T) ∧
      ∀ x y, (Reach H PC x y ∧ ¬ Reach G PC x y) ↔ x ∈ S ∧ y ∈ T := by
  obtain ⟨_,S,T,d,e,a,b,r⟩ := loc
  exact ⟨S,T,d,e,a,b,fun x xs xt => Fibre.irreflexive ((r x x).mpr ⟨xs,xt⟩).1,r⟩

/- A punctured kernel need only absorb the omitted vertices other than v.
The criterion below is necessary and sufficient for all restrictions. -/
variable {R : X → X → Prop} {v : X}
def Punctured (R : X → X → Prop) (v : X) (K : X → Prop) :=
  (∀ x y, K x → K y → ¬ R x y) ∧
  ∀ x, x ≠ v → ¬ K x → ∃ y, K y ∧ R x y

def Safe (R : X → X → Prop) (v : X) :=
  ∀ K, Punctured R v K → ¬ K v → ∃ y, K y ∧ R v y

theorem guardSafe (g : Guard R v) : Safe R v := by
  obtain ⟨w,ne,r,h⟩ := g
  intro K k miss
  by_cases kw : K w
  · exact ⟨w,kw,r⟩
  obtain ⟨y,ky,wy⟩ := k.2 w ne kw
  exact ⟨y,ky,(h _ wy).resolve_left (fun e => miss (e ▸ ky))⟩

theorem exactRestriction (u : Y) :
    (∀ J : X ⊕ Y → Prop, Chain.Kernel (extend R v) J →
      Chain.Kernel R (fun x => J (inl x))) ↔ Safe R v := by
  constructor
  · intro all K k miss
    let J : X ⊕ Y → Prop := Sum.elim K (fun y => y = u)
    have big : Chain.Kernel (extend R v) J := by
      constructor
      · intro x y a b d
        cases x <;> cases y <;> simp [J,Chain.extend] at a b d
        · exact k.1 _ _ a b d
        · exact miss (d ▸ a)
        · exact miss (d ▸ b)
        · exact d (a.trans b.symm)
      · intro x no
        cases x with
        | inl t =>
          by_cases eq : t = v
          · exact ⟨inr u,rfl,eq⟩
          obtain ⟨y,ky,ty⟩ := k.2 t eq no
          exact ⟨inl y,ky,ty⟩
        | inr t => exact ⟨inr u,rfl,show t ≠ u from no⟩
    exact (all J big).2 v miss
  · intro safe J j
    have k : Punctured R v (fun x => J (inl x)) := by
      refine ⟨fun x y => j.1 (inl x) (inl y),?_⟩
      intro x ne no
      obtain ⟨y,jy,r⟩ := j.2 _ no
      cases y with
      | inl t => exact ⟨t,jy,r⟩
      | inr => exact (ne r).elim
    refine ⟨k.1,?_⟩
    intro x no
    by_cases eq : x = v
    · subst x
      exact safe _ k no
    exact k.2 x eq no

def line (i j : Fin 4) := i.val + 1 = j.val
theorem strict : Safe line 0 ∧ ¬ Guard line 0 := by
  constructor
  · intro K k _
    have kz : K 3 := by
      apply Classical.byContradiction
      intro fail
      obtain ⟨y,_,e⟩ := k.2 3 (by decide) fail
      simp [line] at e
      omega
    have nt : ¬ K 2 := fun t => k.1 2 3 t kz rfl
    refine ⟨1,?_,rfl⟩
    apply Classical.byContradiction
    intro fail
    obtain ⟨y,ky,e⟩ := k.2 1 (by decide) fail
    have eq : y = 2 := by simp [line] at e; omega
    exact nt (eq ▸ ky)
  · unfold Guard line
    decide
theorem triangleTurns {x y z : X} {a b c : Nat} (g : Good G PC)
    (xy : G x y a) (yz : G y z b) (zx : G z x c)
    (d : [y,z,x].Nodup) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  simp at d
  exact ⟨g _ _ _ _ _ yz (.step zx trivial (.step xy trivial .nil)) (by simp_all),
    g _ _ _ _ _ zx (.step xy trivial (.step yz trivial .nil)) (by simp; grind),
    g _ _ _ _ _ xy (.step yz trivial (.step zx trivial .nil)) (by simp; grind)⟩

theorem rigid {x y : X} {a a' : Nat}
    (st : Fibre.Strong G) (u : Uniform G 3) (g : Good G PC) (g' : Good H PC)
    (p : Palette G 3) (p' : Palette H 3)
    (ne : x ≠ y) (xy : G x y a) (xy' : H x y a')
    (off : ∀ i j c, (i,j) ≠ (x,y) → G i j c → H i j c) : a = a' := by
  obtain ⟨l,q,t,_,d⟩ := st y x ne.symm
  have n := u y (l ++ [x]).length ⟨_,_,rotate_run t xy none,d,rfl,by simp⟩
  simp at n
  obtain ⟨i,j,rfl⟩ : ∃ i j, l = [i,j] := by
    match l with
    | [i,j] => exact ⟨i,j,rfl⟩
    | [] | [_] | _::_::_::_ => simp at n
  cases t with
  | @step _ z b _ _ _ _ yz _ t =>
    cases t with
    | @step _ w c _ _ _ _ zw _ t =>
      cases t
      have zx := zw
      have dx : j ≠ x := by simp at d; grind
      have r := triangleTurns g xy yz zx d
      have s := triangleTurns g' xy' (off _ _ _ (by simp [ne.symm]) yz)
        (off _ _ _ (by simp [dx]) zx) d
      have := p _ _ _ xy
      have := p _ _ _ yz
      have := p _ _ _ zx
      have := p' _ _ _ xy'
      omega
end PeerReview
#print axioms PeerReview.rigid
#print axioms PeerReview.strict
#print axioms PeerReview.exactParity
#print axioms PeerReview.disjointGrid
#print axioms PeerReview.guardSafe
#print axioms PeerReview.exactRestriction
