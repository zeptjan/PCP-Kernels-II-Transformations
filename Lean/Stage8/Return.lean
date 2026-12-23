import Applications
namespace Stretch.Multi
open Fibre Blocks Pairs
open scoped Classical
noncomputable section
variable {V W U : Type} {G : Graph V} {f : W → V} {g : U → V} {S : V → Prop}

-- An open return has no closing colour test. The endpoints will be distinct copies.
def Return (G : Graph V) (S : V → Prop) (i : V) :=
  ∃ y c l q, G i y c ∧ Run G PC (some c) y l i q ∧ Allowed S l

theorem returns_iff (s : Copies f S) {a b} (ne : a ≠ b) (eq : f a = f b) :
    Reach (splitGraph G f) PC a b ↔ Return G S (f a) := by
  constructor
  · rintro ⟨l,q,r,n,d⟩
    cases r with
    | nil => contradiction
    | @step _ y c _ l _ _ e _ t =>
      have nd := (List.nodup_cons.mp (simple_end.mp d).1).2
      refine ⟨f y,c,l.map f,q,e,?_,?_⟩
      · exact (show Run G PC (some c) (f y) (l.map f) (f a) q from by rw [eq]; exact mapped t)
      · unfold Allowed
        rw [List.pairwise_map]
        apply List.Pairwise.imp _ nd
        intro i j ij same
        exact (s.many _).mpr ⟨i,j,rfl,same.symm,ij⟩
  · rintro ⟨y,c,l,q,e,t,d⟩
    obtain ⟨u,_,k,h,m⟩ := shorten t
    have miss := Minimal.end_miss k m
    obtain ⟨w,ws,fw,sw,r,nd⟩ := lift_back s k m (List.Pairwise.sublist h d) eq.symm
    have off (x) (hx : f x = f a) : x ∉ ws := by
      intro i
      exact miss (sw ▸ (List.mem_map.mpr ⟨x,i,hx⟩ : f a ∈ ws.map f))
    refine ⟨_,_,.step (y := w) (c := c) (by simpa [splitGraph,fw] using e) trivial r,
      List.cons_ne_nil _ _,simple_end.mpr ⟨List.nodup_cons.mpr ⟨off a rfl,nd⟩,?_⟩⟩
    exact fun i => (List.mem_cons.mp i).elim (Ne.symm ne) (off b eq.symm)

theorem all_pairs (s : Copies f S) (t : Copies g S) {a b c d}
    (ab : a ≠ b) (cd : c ≠ d) (ac : f a = g c) (bd : f b = g d) :
    Reach (splitGraph G f) PC a b ↔ Reach (splitGraph G g) PC c d := by
  by_cases e : f a = f b
  · rw [returns_iff s ab e,returns_iff t cd (by rwa [← ac,← bd]),ac]
  · exact stable_reach s t e ac bd

theorem can_choose (s : Copies f S) (G : Graph V) (i : V) :
    Feasible (Reach (splitGraph G f) PC) f i := by
  by_cases e : Return G S i
  · obtain ⟨a,fa⟩ := s.onto i
    refine ⟨fun x => x = a,⟨?_,?_,?_⟩⟩
    · rintro _ rfl
      exact fa
    · rintro _ _ rfl rfl
      exact irreflexive
    · intro x hx n
      change f x = i at hx
      exact ⟨a,rfl,(returns_iff s n (hx.trans fa.symm)).mpr (by rwa [hx])⟩
  · refine ⟨fun x => f x = i,⟨fun _ h => h,?_,fun _ h n => False.elim (n h)⟩⟩
    intro x y hx hy r
    by_cases ne : x = y
    · subst y
      exact irreflexive r
    change f x = i at hx
    exact e (hx ▸ (returns_iff s ne (hx.trans (Eq.symm hy))).mp r)

theorem general_exists (s : Copies f S) (t : Copies g S) (G : Graph V) :
    (∃ P, Kernel (splitGraph G f) PC P) ↔ ∃ Q, Kernel (splitGraph G g) PC Q := by
  simp only [← interpretation]
  exact (preserve_exists s.onto (clone_law s) (can_choose s G)).trans
    (preserve_exists t.onto (clone_law t) (can_choose t G)).symm

theorem local_count (s : Copies f S) (G : Graph V) (M : Listing W) (i : V) :
    multiplicity M (Reach (splitGraph G f) PC) f i =
      if Return G S i then mult M f i else 1 := by
  unfold multiplicity
  have nd : (options M (Reach (splitGraph G f) PC) f i).Nodup :=
    (subsets_unique M.unique).sublist List.filter_sublist
  split
  next e =>
    let singleton := fun x : W => fun y => y = x
    have inj : ∀ a ∈ copies M f i, ∀ b ∈ copies M f i, singleton a = singleton b → a = b := by
      intro a _ b _ h
      exact (congrFun h a).mp rfl
    have unique := map_unique (M.unique.sublist List.filter_sublist) singleton inj
    have mlen : mult M f i = ((copies M f i).map singleton).length := by simp [mult]
    rw [mlen]
    apply size_eq nd unique
    intro P
    rw [option_mem,List.mem_map]
    constructor
    · intro k
      obtain ⟨a,h⟩ := Local.nonempty s.onto k
      have fa : f a = i := k.inside _ h
      refine ⟨a,(copies_mem M a).mpr fa,?_⟩
      funext x
      apply propext
      constructor
      · rintro rfl
        exact h
      · intro j
        have fx : f x = i := k.inside _ j
        exact Classical.byContradiction fun ne => k.indep x a j h
          ((returns_iff s ne (fx.trans fa.symm)).mpr (by rwa [fx]))
    · rintro ⟨a,m,rfl⟩
      have fa := (copies_mem M _).mp m
      refine ⟨?_,?_,?_⟩
      · rintro _ rfl
        exact fa
      · rintro _ _ rfl rfl
        exact irreflexive
      · intro x hx n
        change f x = i at hx
        exact ⟨a,rfl,(returns_iff s n (hx.trans fa.symm)).mpr (by rwa [hx])⟩
  next e =>
    let whole := fun x => f x = i
    have uniq : [whole].Nodup := by simp
    apply size_eq nd uniq
    intro P
    rw [option_mem,List.mem_singleton]
    have no (x y) (hx : f x = i) (hy : f y = i) : ¬Reach (splitGraph G f) PC x y := by
      intro r
      by_cases h : x = y
      · subst y
        exact irreflexive r
      exact e (hx ▸ (returns_iff s h (hx.trans hy.symm)).mp r)
    constructor
    · intro k
      funext x
      apply propext
      refine ⟨k.inside _,fun hx => Classical.byContradiction fun m => ?_⟩
      obtain ⟨y,h,r⟩ := k.abs x hx m
      exact no x y hx (k.inside _ h) r
    · rintro rfl
      exact ⟨fun _ h => h,no,fun _ h n => False.elim (n h)⟩

-- Explicit polynomial valid without strong connectivity or proper cycles.
theorem arbitrary_count (s : Copies f S) (G : Graph V) (L : Listing V) (M : Listing W) :
    countK M (splitGraph G f) =
      poly L (fun i => if Return G S i then mult M f i else 1)
        (solutions L (Via G S)) := by
  rw [unrestricted_clone_count s]
  have eq := funext (local_count s G M)
  rw [eq]
end
end Stretch.Multi
