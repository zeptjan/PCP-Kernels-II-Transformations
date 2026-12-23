import Classification
import Bridge

namespace Recovery
open Family Repair Deletion
def enabled (m : Mask) (v : V) := ¬leftSide v ∧ m v.1 (slot v.2) = true
def query (i j : B) : V := rot (i,oddPos j)

theorem sameRelation (m n : Mask) : P m allV = P n allV := by
  funext x y
  exact propext ((closure m x y).trans (closure n x y).symm)

theorem recover (m : Mask) (i j : B) :
    count m (query i j) = if m i j then 7 else 5 := by
  have h : ∀ a b : B, ¬leftSide (p (query a b) 5) ∧ slot (p (query a b) 5).2 = b := by
    unfold leftSide
    decide +kernel
  simp only [count,extra,(h i j).1,(h i j).2,not_false_eq_true,true_and]
  rfl

theorem reconstruction : Function.Injective (fun m i j => count m (query i j)) := by
  intro m n h
  funext i j
  have x : count m (query i j) = count n (query i j) := congrFun (congrFun h i) j
  rw [recover,recover] at x
  cases a : m i j <;> cases b : n i j <;> simp [a,b] at x ⊢

-- Even an adaptive reconstruction by single-deletion counts must
-- read these nine locations in the worst case.
theorem necessary (i j : B) :
    ∃ m n : Mask, m ≠ n ∧ ∀ d, d ≠ query i j → count m d = count n d := by
  let m : Mask := fun _ _ => false
  let n : Mask := fun a b => decide (a=i ∧ b=j)
  refine ⟨m,n,fun eq => ?_,?_⟩
  · have h : m i j = n i j := congrFun (congrFun eq i) j
    simp [m,n] at h
  intro d hd
  have invert : ∀ v : V, ¬leftSide (p v 5) → v = query v.1 (slot (p v 5).2) := by
    rw [Prod.forall]; unfold leftSide; decide +kernel
  have ne : ¬ extra n d := by
    rintro ⟨odd,eq⟩
    obtain ⟨a,b⟩ := of_decide_eq_true eq
    exact hd ((invert d odd).trans (by rw [a,b]))
  simp [count,ne,show ¬extra m d by simp [extra,m]]

theorem sevens (m : Mask) (d : V) :
    count m d = 7 ↔ ∃ v, enabled m v ∧ rot v = d := by
  have f : ∀ v, rot (p v 5) = v ∧ p (rot v) 5 = v := by rw [Prod.forall]; decide +kernel
  have eq : extra m d ↔ enabled m (p d 5) := Iff.rfl
  rw [count]
  split
  ·
    rename_i h
    exact iff_of_true rfl ⟨_,eq.mp h,(f d).1⟩
  · rename_i no
    refine iff_of_false (by decide) ?_
    rintro ⟨v,h,rfl⟩
    exact no (eq.mpr (by rw [(f v).2]; exact h))

-- Optional position two steps beyond the chord source.
def window (t j : T) (b : Bool) :=
  j=t ∨ j=t+5 ∨ j=t+4 ∨ j=t+3 ∨ (j=t+2 ∧ b=true)
def keep (v : V) (b : Bool) : Part V := fun w =>
  w.1=v.1+1 ∨ (w.1=v.1 ∧ window v.2 w.2 b)
theorem shape_inj : Function.Injective (fun z : V × Bool => keep z.1 z.2) := by
  rintro ⟨⟨i,t⟩,a⟩ ⟨⟨j,u⟩,b⟩ eq
  change keep (i,t) a = keep (j,u) b at eq
  have unique (k : B) (s : T) (c : Bool) (r : B) :
      Full (keep (k,s) c) r ↔ r=k+1 := by
    constructor
    · intro h
      have bad : ∀ l : T, ∀ d : Bool, ¬window l (l+1) d := by unfold window; decide
      exact (h (s+1)).resolve_right (fun x => bad s c x.2)
    · exact fun h _ => .inl h
  have ij : i=j := by
    have x := (unique i t a (i+1)).mpr rfl
    rw [eq,unique] at x
    exact (show ∀ p q : B, p+1=q+1 → p=q by decide) i j x
  subst j
  have same (k : T) : window t k a ↔ window u k b := by
    have h := congrFun eq (i,k)
    simpa [keep,show i ≠ i+1 from (show ∀ p : B, p ≠ p+1 by decide) i] using Iff.of_eq h
  have known : ∀ s q : T, ∀ c d : Bool, (∀ k, window s k c ↔ window q k d) →
      s=q ∧ c=d := by unfold window; decide +kernel
  obtain ⟨rfl,rfl⟩ := known t u a b same
  rfl

theorem eights (m : Mask) (U : Part V) :
    Spectrum.attains m U ↔ ∃ v b, enabled m v ∧ keep v b = U := by
  classical
  have row : ∀ i : B, i ≠ i+1 ∧ i+2 ≠ i+1 ∧ i+2 ≠ i ∧
      ∀ k, k=i ∨ k=i+1 ∨ k=i+2 := by decide
  constructor
  · rintro ⟨i,t,h,f,n,w⟩
    refine ⟨(i,t),decide (U (i,t+2)),h,?_⟩
    funext ⟨k,j⟩
    apply propext
    obtain ⟨a,b,c,r⟩ := row i
    rcases r k with rfl|rfl|rfl
    · simpa [keep,window,a] using (w j).symm
    · exact iff_of_true (.inl rfl) (f j)
    · simp [keep,b,c,n]
  · rintro ⟨⟨i,t⟩,b,h,rfl⟩
    obtain ⟨a,c,d,_⟩ := row i
    refine ⟨i,t,h,fun _ => .inl rfl,fun j => ?_,fun j => ?_⟩
    · simp [keep,c,d]
    · have special : ∀ p : T, ∀ z : Bool, window p (p+2) z ↔ z=true := by
        unfold window; decide +kernel
      simp only [keep,a,false_or,true_and,special]
      rfl
#print axioms sameRelation
#print axioms reconstruction
#print axioms necessary
#print axioms sevens
#print axioms shape_inj
#print axioms eights
end Recovery
