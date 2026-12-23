import Weights
namespace Stretch.Blocks
open Fibre
variable {V W U : Type} {R : Rel V} {T : Rel W} {D : Rel U}
  {f : W → V} {g : U → W} {J : U → Prop} {A K : V → Prop}

theorem image_comp (f : W → V) (g : U → W) (J : U → Prop) :
    imageK f (imageK g J) = imageK (f ∘ g) J := by
  funext i
  apply propext
  constructor
  · rintro ⟨_,⟨a,m,rfl⟩,h⟩
    exact ⟨a,m,h⟩
  · rintro ⟨a,m,h⟩
    exact ⟨_,⟨a,m,rfl⟩,h⟩

theorem coarse_slice (f : W → V) (g : U → W) (J : U → Prop) (i : V) :
    imageK g (slice (f ∘ g) J i) = slice f (imageK g J) i := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,⟨m,h⟩,rfl⟩
    exact ⟨⟨a,m,rfl⟩,h⟩
  · rintro ⟨⟨a,m,rfl⟩,h⟩
    exact ⟨a,⟨m,h⟩,rfl⟩

theorem fine_slice {i : V} {x : W} (e : f x = i) :
    slice g (slice (f ∘ g) J i) x = slice g J x := by
  subst i
  funext a
  apply propext
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,congrArg f h.2⟩,h.2⟩⟩

theorem nested (b : Law T D g) :
    Valid D (f ∘ g) J ↔ Valid T f (imageK g J) ∧ Valid D g J := by
  have local_iff (i : V) :
      Local D (f ∘ g) i (slice (f ∘ g) J i) ↔
      Local T f i (slice f (imageK g J) i) ∧ Valid D g (slice (f ∘ g) J i) := by
    have h := b (fun x => f x = i) (slice (f ∘ g) J i)
    rw [coarse_slice] at h
    exact h
  constructor
  · intro k
    constructor
    · intro i m
      rw [image_comp] at m
      exact ((local_iff i).mp (k i m)).1
    · intro x m
      have h : imageK (f ∘ g) J (f x) := by
        rw [← image_comp]
        exact ⟨x,m,rfl⟩
      have v := ((local_iff _).mp (k _ h)).2
      have w : imageK g (slice (f ∘ g) J (f x)) x := by
        rw [coarse_slice]
        exact ⟨m,rfl⟩
      simpa only [fine_slice (f := f) (x := x) rfl] using v x w
  · rintro ⟨h,k⟩ i m
    rw [← image_comp] at m
    refine (local_iff i).mpr ⟨h i m,?_⟩
    intro x a
    rw [coarse_slice] at a
    rw [fine_slice a.2]
    exact k _ a.1

theorem compose (a : Law R T f) (b : Law T D g) : Law R D (f ∘ g) := by
  intro A J
  have h := b (fun y => A (f y)) J
  rw [a A,image_comp,and_assoc,← nested b] at h
  exact h

def Feasible (T : Rel W) (f : W → V) (i : V) := ∃ P, Local T f i P

-- A block may have no kernel. Exactly the supports avoiding all such blocks lift.
theorem lift_iff (onto : ∀ i, ∃ x, f x = i) (law : Law R T f) :
    (∃ P, On T (fun x => A (f x)) P ∧ imageK f P = K) ↔
    On R A K ∧ ∀ i, K i → Feasible T f i := by
  constructor
  · rintro ⟨P,k,rfl⟩
    obtain ⟨a,b⟩ := (law A P).mp k
    exact ⟨a,fun i m => ⟨_,b i m⟩⟩
  · rintro ⟨k,h⟩
    classical
    let p (i : V) : W → Prop := if m : K i then Classical.choose (h i m) else fun _ => False
    have loc (i : V) (m : K i) : Local T f i (p i) := by
      simpa only [p,dif_pos m] using Classical.choose_spec (h i m)
    let J := assemble f p
    have sl : slice f J = p := by
      funext i x
      apply propext
      constructor
      · rintro ⟨a,rfl⟩
        exact a
      · intro a
        by_cases m : K i
        · have e : f x = i := (loc i m).inside x a
          exact ⟨by simpa [J,assemble,e] using a,e⟩
        · simp [p,m] at a
    have im : imageK f J = K := by
      funext i
      change (∃ x, slice f J i x) = K i
      rw [sl]
      apply propext
      constructor
      · rintro ⟨x,a⟩
        exact Classical.byContradiction fun n => by simp [p,n] at a
      · exact fun m => Local.nonempty onto (loc i m)
    refine ⟨J,(law A J).mpr ⟨by rwa [im],?_⟩,im⟩
    intro i m
    rw [im] at m
    rw [sl]
    exact loc i m

theorem preserve_exists (onto : ∀ i, ∃ x, f x = i) (law : Law R T f)
    (possible : ∀ i, Feasible T f i) :
    (∃ P, All T P) ↔ ∃ K, All R K := by
  constructor
  · rintro ⟨P,k⟩
    exact ⟨_,((law (fun _ => True) P).mp k).1⟩
  · rintro ⟨K,k⟩
    obtain ⟨P,m,_⟩ := (lift_iff onto law (A := fun _ => True) (K := K)).mpr
      ⟨k,fun i _ => possible i⟩
    exact ⟨P,m⟩

theorem unique_lift (onto : ∀ i, ∃ x, f x = i) (law : Law R T f)
    (possible : ∀ i, Feasible T f i)
    (single : ∀ i P Q, Local T f i P → Local T f i Q → P = Q)
    (k : On R A K) :
    ∃ P, On T (fun x => A (f x)) P ∧ imageK f P = K ∧
      ∀ Q, On T (fun x => A (f x)) Q → imageK f Q = K → P = Q := by
  obtain ⟨P,p,e⟩ := (lift_iff onto law (A := A) (K := K)).mpr ⟨k,fun i _ => possible i⟩
  refine ⟨P,p,e,?_⟩
  intro Q q u
  funext x
  by_cases m : K (f x)
  · have t := single (f x) _ _ (((law A P).mp p).2 _ (by rwa [e]))
      (((law A Q).mp q).2 _ (by rwa [u]))
    simpa [slice] using congrFun t x
  · apply propext
    constructor
    · exact fun i => False.elim (m (e ▸ (show imageK f P (f x) from ⟨x,i,rfl⟩)))
    · exact fun i => False.elim (m (u ▸ (show imageK f Q (f x) from ⟨x,i,rfl⟩)))
end Stretch.Blocks
