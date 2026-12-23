import Width
import Small
namespace Stretch.Six
open Blocks
variable {X I : Type} {G : Graph X} {D : Cover G 2} {H : Rel I}

-- A branch set is connected if every predicate preserved along its
-- internal edges propagates from any one member to every other member.
def Connected (R : Rel X) (B : X → Prop) :=
  ∀ P : X → Prop, (∀ x y, B x → B y → R x y → P x → P y) →
    ∀ x y, B x → B y → P x → P y
structure Model (R : Rel X) (H : Rel I) (B : I → X → Prop) : Prop where
  nonempty : ∀ i, ∃ x, B i x
  disjoint : ∀ i k x, B i x → B k x → i = k
  conn : ∀ i, Connected R (B i)
  touch : ∀ i k, H i k → ∃ x y, B i x ∧ B k y ∧ R x y

def Rich (H : Rel I) := ∀ i, ∃ u v w, u ≠ i ∧ v ≠ i ∧ w ≠ i ∧ u ≠ v ∧
    u ≠ w ∧ v ≠ w ∧ H i u ∧ H i v ∧ H i w

variable {B : I → X → Prop} {n : Nat}
theorem lowerNeighbour (rich : Rich H) (m : Model (Join D.up) H B)
    (limit : ∀ i x, B i x → D.rank x ≤ n)
    {i x} (bx : B i x) (eq : D.rank x = n) :
    ∃ y, B i y ∧ y ∈ D.up x := by
  apply Classical.byContradiction
  intro no
  have only (z) (bz : B i z) : z = x := by
    apply m.conn i (fun v => v = x) _ x z bx bz rfl
    rintro _ y _ by' e rfl
    rcases e with e|e
    · exact False.elim (no ⟨_,by',e⟩)
    · have := D.down _ _ e
      have := limit _ _ by'
      omega
  have link (j) (t' : H i j) : ∃ y ∈ D.up x, B j y := by
    obtain ⟨s,y,bs,by',e⟩ := m.touch _ _ t'
    obtain rfl := only s bs
    refine ⟨y,?_,by'⟩
    rcases e with e|e
    · exact e
    have := D.down _ _ e
    have := limit _ _ by'
    omega
  obtain ⟨u,v,w,_,_,_,uv,uw,vw,tu,tv,tw⟩ := rich i
  obtain ⟨a,ma,ba'⟩ := link u tu
  obtain ⟨b,mb,bb⟩ := link v tv
  obtain ⟨c,mc,bc⟩ := link w tw
  have ab : a ≠ b := by rintro rfl; exact uv (m.disjoint _ _ _ ba' bb)
  have ac : a ≠ c := by rintro rfl; exact uw (m.disjoint _ _ _ ba' bc)
  have bcn : b ≠ c := by rintro rfl; exact vw (m.disjoint _ _ _ bb bc)
  have len := listBound (r := D.up x) (l := [a,b,c]) (by simp [ab,ac,bcn])
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> assumption)
  have sz := D.size x
  simp at len
  omega

theorem compress (irr : ∀ i, ¬H i i) (rich : Rich H) (m : Model (Join D.up) H B)
    (limit : ∀ i x, B i x → D.rank x ≤ n) :
    ∃ C, Model (Join D.up) H C ∧ ∀ i x, C i x → D.rank x < n := by
  let C := fun i x => B i x ∧ D.rank x < n
  have choose (i : I) (x : X) : ∃ z, B i x → C i z ∧
      (D.rank x < n → z = x) ∧ (D.rank x = n → z ∈ D.up x) := by
    by_cases bx : B i x
    · by_cases eq : D.rank x = n
      · obtain ⟨y,by',e⟩ := lowerNeighbour (D := D) rich m limit bx eq
        have := D.down x y e
        exact ⟨y,fun _ => ⟨⟨by',by omega⟩,by intro; omega,fun _ => e⟩⟩
      have lt := limit i x bx
      exact ⟨x,fun _ => ⟨⟨bx,by omega⟩,fun _ => rfl,fun h => (eq h).elim⟩⟩
    exact ⟨x,fun h => (bx h).elim⟩
  let f := fun i x => Classical.choose (choose i x)
  have data (i x) (bx : B i x) : C i (f i x) ∧
      (D.rank x < n → f i x = x) ∧ (D.rank x = n → f i x ∈ D.up x) :=
    Classical.choose_spec (choose i x) bx
  have preserve (i k x y) (bx : B i x) (by' : B k y) (xy : Join D.up x y)
      (neq : f i x ≠ f k y) : Join D.up (f i x) (f k y) := by
    obtain ⟨_,lx,hx⟩ := data i x bx
    obtain ⟨_,ly,hy⟩ := data k y by'
    have mx := limit i x bx
    have my := limit k y by'
    rcases xy with xy|xy
    · have := D.down _ _ xy
      have ey := ly (by omega)
      rw [ey] at neq ⊢
      by_cases top : D.rank x = n
      · exact D.clique _ _ _ (hx top) xy neq
      · rw [lx (by omega)]; exact .inl xy
    · have := D.down _ _ xy
      have ex := lx (by omega)
      rw [ex] at neq ⊢
      by_cases top : D.rank y = n
      · exact D.clique _ _ _ xy (hy top) neq
      · rw [ly (by omega)]; exact .inr xy
  refine ⟨C,⟨?_,fun i k x a b => m.disjoint i k x a.1 b.1,?_,?_⟩,fun _ _ t => t.2⟩
  · intro i
    obtain ⟨x,bx⟩ := m.nonempty i
    exact ⟨_,(data i x bx).1⟩
  · intro i P step x y cx cy px
    have lift : ∀ a b, B i a → B i b → Join D.up a b → P (f i a) → P (f i b) := by
      intro a b ha hb e p
      by_cases eq : f i a = f i b
      · rwa [← eq]
      exact step _ _ (data _ _ ha).1 (data _ _ hb).1 (preserve i i a b ha hb e eq) p
    have h' := m.conn i (fun z => P (f i z)) lift x y cx.1 cy.1
    change P (f i x) → P (f i y) at h'
    rw [(data i x cx.1).2.1 cx.2,(data i y cy.1).2.1 cy.2] at h' <;> exact h' px
  · intro i k e
    obtain ⟨x,y,bx,by',xy⟩ := m.touch i k e
    have cx := (data i x bx).1
    have cy := (data k y by').1
    refine ⟨_,_,cx,cy,preserve i k x y bx by' xy ?_⟩
    intro eq
    rw [eq] at cx
    have same := m.disjoint _ _ _ cx.1 cy.1
    subst k
    exact irr i e

theorem noModel (i₀ : I) (irr : ∀ i, ¬H i i) (rich : Rich H) (D : Cover G 2)
    (n) (bound : ∀ x, D.rank x < n) : ¬ ∃ B, Model (Adj G) H B := by
  rintro ⟨B,m⟩
  have lift : Model (Join D.up) H B := by
    refine ⟨m.nonempty,m.disjoint,?_,?_⟩
    · intro i P step
      exact m.conn i P (fun x y u v e => step x y u v (D.edge x y e))
    · intro i k e
      obtain ⟨x,y,u,v,a⟩ := m.touch i k e
      exact ⟨x,y,u,v,D.edge _ _ a⟩
  have aux (k : Nat) (C) (c : Model (Join D.up) H C)
      (bnd : ∀ i x, C i x → D.rank x < k) : False := by
    induction k generalizing C with
    | zero =>
      obtain ⟨x,hx⟩ := c.nonempty i₀
      exact Nat.not_lt_zero _ (bnd i₀ x hx)
    | succ k ih =>
      obtain ⟨B',m',low⟩ := compress (D := D) (n := k) irr rich c
        (fun i x hi => Nat.le_of_lt_succ (bnd i x hi))
      exact ih B' m' low
  exact aux n B lift (fun _ x _ => bound x)

def K5 : Rel (Fin 5) := fun i j => i ≠ j
def K33 : Rel (Bool × Fin 3) := fun i j => i.1 ≠ j.1
def Wagner (G : Graph X) :=
  (¬ ∃ B, Model (Adj G) K5 B) ∧ (¬ ∃ B, Model (Adj G) K33 B)

theorem richFive : Rich K5 := by
  intro i
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,2,3,by unfold K5; decide⟩
  · exact ⟨0,2,3,by unfold K5; decide⟩
  · exact ⟨0,1,3,by unfold K5; decide⟩
  · exact ⟨0,1,2,by unfold K5; decide⟩
  · exact ⟨0,1,2,by unfold K5; decide⟩

theorem richBipartite : Rich K33 := by
  rintro ⟨b,i⟩
  exact ⟨(!b,0),(!b,1),(!b,2),by cases b <;> simp [K33]⟩

theorem planarCertificate (d : Plan) : Wagner (Arc6 d) := by
  have non : (listAll d).items ≠ [] :=
    fun e => by have hx := (listAll d).full (V.j J.a); simp [e] at hx
  obtain ⟨x,_,best⟩ := maxRank _ (cover d).rank non
  have bound (y) := Nat.lt_succ_of_le (best y ((listAll d).full y))
  exact ⟨noModel 0 (fun _ z => z rfl) richFive (cover d) _ bound,
    noModel (false,0) (fun _ z => z rfl) richBipartite (cover d) _ bound⟩
end Stretch.Six
