import Composition
namespace Stretch.Blocks
open Fibre
variable {V W : Type} {R : Rel V} {T : Rel W} {f : W → V}
  {J : W → Prop} {A K : V → Prop}

def plus (K : V → Prop) (i : V) := fun x => K x ∨ x = i

-- For a fixed candidate, test only its support and one omitted block at a time.
theorem restrict_on {B : V → Prop} (k : On R A K)
    (inside : ∀ i, K i → B i) (sub : ∀ i, B i → A i) : On R B K :=
  ⟨inside,k.indep,fun i e => k.abs i (sub i e)⟩

theorem from_one_more {I : Type} (g : V → I) (B E : I → Prop)
    (supp : ∀ x, K x → B (g x)) (sub : ∀ i, B i → E i)
    (self : On R (fun x => B (g x)) K)
    (plusOne : ∀ i, E i → On R (fun x => plus B i (g x)) K) :
    On R (fun x => E (g x)) K :=
  ⟨fun x m => sub _ (supp x m),self.indep,fun x e => (plusOne _ e).abs x (.inr rfl)⟩

def Test (R : Rel V) (T : Rel W) (f : W → V) (J : W → Prop) (A : V → Prop) :=
  On T (fun x => A (f x)) J ↔ On R A (imageK f J) ∧ Valid T f J

def ShortTests (R : Rel V) (T : Rel W) (f : W → V) :=
  ∀ J, Test R T f J (imageK f J) ∧ ∀ i, Test R T f J (plus (imageK f J) i)

-- No uniformity hypothesis. This characterizes the correspondence, not
-- merely numerical equality, and does not assume that a kernel exists.
theorem mask_criterion : Law R T f ↔ ShortTests R T f := by
  constructor
  · exact fun law J => ⟨law _ J,fun _ => law _ J⟩
  · intro tests A J
    obtain ⟨base,one⟩ := tests J
    have inside : ∀ x, J x → imageK f J (f x) := fun x m => ⟨x,m,rfl⟩
    have inc (s : ∀ i, imageK f J i → A i) (i) (ai : A i) :
        ∀ j, plus (imageK f J) i j → A j := by
      rintro j (m|rfl)
      · exact s j m
      · exact ai
    constructor
    · intro k
      have sub : ∀ i, imageK f J i → A i := by
        rintro _ ⟨x,m,rfl⟩
        exact k.inside _ m
      obtain ⟨b,v⟩ := base.mp (restrict_on k inside (fun _ => sub _))
      refine ⟨from_one_more id _ A (fun _ => id) sub b ?_,v⟩
      intro i a
      exact ((one i).mp (restrict_on k (fun x m => .inl (inside x m))
        (fun x => inc sub i a _))).1
    · rintro ⟨k,v⟩
      have b := base.mpr ⟨restrict_on k (fun _ => id) k.inside,v⟩
      refine from_one_more f _ A inside k.inside b ?_
      intro i a
      exact (one i).mpr ⟨restrict_on k (fun _ m => .inl m) (inc k.inside i a),v⟩

-- A closed part can be solved first. Closure is in actual reachability.
def Closed (R : Rel V) (B : V → Prop) := ∀ x y, B x → R x y → B y
def Part (K B : V → Prop) := fun x => K x ∧ B x
def Outside (K B : V → Prop) := fun x => K x ∧ ¬B x
def Remaining (R : Rel V) (B P : V → Prop) := fun x => ¬B x ∧ ¬Hit R x P

theorem decompose {B : V → Prop} (cl : Closed R B) (K : V → Prop) :
    All R K ↔ On R B (Part K B) ∧ On R (Remaining R B (Part K B)) (Outside K B) := by
  constructor
  · intro k
    constructor
    · refine ⟨fun _ i => i.2,fun _ _ i j => k.indep _ _ i.1 j.1,?_⟩
      intro x bx nx
      obtain ⟨y,m,t⟩ := k.abs x trivial (fun h => nx ⟨h,bx⟩)
      exact ⟨y,⟨m,cl x y bx t⟩,t⟩
    · refine ⟨?_,fun _ _ i j => k.indep _ _ i.1 j.1,?_⟩
      · intro x i
        exact ⟨i.2,fun ⟨_,j,t⟩ => k.indep _ _ i.1 j.1 t⟩
      · intro x ax nx
        obtain ⟨y,m,t⟩ := k.abs x trivial (fun h => nx ⟨h,ax.1⟩)
        exact ⟨y,⟨m,fun by' => ax.2 ⟨y,⟨m,by'⟩,t⟩⟩,t⟩
  · rintro ⟨b,k⟩
    refine ⟨fun _ _ => trivial,?_,?_⟩
    · intro x y i j t
      by_cases bx : B x
      · exact b.indep _ _ ⟨i,bx⟩ ⟨j,cl x y bx t⟩ t
      by_cases by' : B y
      · exact (k.inside _ ⟨i,bx⟩).2 ⟨_,⟨j,by'⟩,t⟩
      exact k.indep _ _ ⟨i,bx⟩ ⟨j,by'⟩ t
    · intro x _ nx
      by_cases bx : B x
      · obtain ⟨y,m,t⟩ := b.abs _ bx (fun i => nx i.1)
        exact ⟨y,m.1,t⟩
      by_cases e : Hit R x (Part K B)
      · obtain ⟨y,m,t⟩ := e
        exact ⟨y,m.1,t⟩
      obtain ⟨y,m,t⟩ := k.abs _ ⟨bx,e⟩ (fun i => nx i.1)
      exact ⟨y,m.1,t⟩
end Stretch.Blocks
