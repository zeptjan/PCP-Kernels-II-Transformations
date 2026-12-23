import Spectrum
namespace Spectrum
open Repair Family
open scoped Classical
noncomputable section
def slice (U : Part V) (i : B) : R := encode fun t => decide (U (i,t))
def active (m : Mask) (U : Part V) (i : B) : R := encode fun t =>
  decide (U (i,t) ∧ U (i,t+3) ∧ ¬leftSide (i,t) ∧ m i (slot t) = true)
def dataOf (m : Mask) (U : Part V) (i : B) : D := ⟨slice U i,active m U i⟩

theorem slice_bit (U : Part V) (i : B) (t : T) : bit (slice U i) t ↔ U (i,t) := by
  simp [slice, read]
theorem active_bit (m : Mask) (U : Part V) (i : B) (t : T) :
    bit (active m U i) t ↔ U (i,t) ∧ U (i,t+3) ∧ ¬leftSide (i,t) ∧ m i (slot t) = true := by
  simp [active, read]
theorem covered (m : Mask) (U : Part V) (i : B) : dataOf m U i ∈ dataRows := by
  refine List.mem_flatMap.mpr ⟨slice U i,List.mem_finRange _,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨active m U i,List.mem_finRange _,rfl⟩,?_⟩⟩
  apply List.all_eq_true.mpr
  intro t _
  simp only [dataOf,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,beq_iff_eq,slice_bit]
  by_cases h : bit (active m U i) t
  · have a := (active_bit _ _ _ _).mp h
    have e := a.2.2.1
    unfold leftSide at e
    exact .inr ⟨⟨by dsimp at e; omega,a.1⟩,a.2.1⟩
  · exact .inl (by simpa using h)

theorem turn (i : B) (t : T) : col (i,t) ≠ col (i,t+1) :=
  (show ∀ a : B, ∀ b : T, col (a,b) ≠ col (a,b+1) by decide +kernel) i t

-- S is the remaining graph during the search. Only vertices in i
-- have been dropped. Next-block targets are all still available.
theorem go_spec (m : Mask) (U K : Part V) (i : B) (n : Nat)
    (S : Part V) (u : T → Bool) (l : List T) (len : l.length = n)
    (ss : sub S U) (atI : ∀ j, u j ↔ S (i,j))
    (cover : ∀ j, S (i,j) → j ∈ l)
    (nxt : ∀ j, K (i+1,j) → S (i+1,j)) (t : T) :
    go (active m U i) (slice K i) (slice K (i+1)) n u t ↔
      ∃ v, K v ∧ P m S (i,t) v := by
  induction n generalizing S u l t with
  | zero =>
    constructor
    · intro h; contradiction
    · rintro ⟨v,_,p⟩
      have := List.length_pos_of_mem (cover t p.ends.1)
      omega
  | succ n ih =>
    simp only [go,Bool.and_eq_true,Bool.or_eq_true,atI,slice_bit,active_bit]
    have rotNe : t ≠ t+1 := (show ∀ j : T, j ≠ j+1 by decide) t
    have choNe : t ≠ t+3 := (show ∀ j : T, j ≠ j+3 by decide) t
    have jumpNe : i+1 ≠ i := (show ∀ j : B, j+1 ≠ j by decide) i
    have recStep (s : S (i,t)) :
        go (active m U i) (slice K i) (slice K (i+1)) n
          (fun j => u j && j != t) (t+1) ↔
          ∃ v, K v ∧ P m (dropV S (i,t)) (i,t+1) v := by
      apply ih _ _ (l.erase t)
      · rw [List.length_erase_of_mem (cover t s),len]; rfl
      · exact fun _ h => ss _ h.1
      · intro j; simp [dropV,atI]
      · intro j h
        exact (List.mem_erase_of_ne (show j ≠ t from fun e =>
          h.2 (congrArg (fun z => (i,z)) e))).mpr (cover j h.1)
      · exact fun j h => ⟨nxt j h,fun e => jumpNe (congrArg Prod.fst e)⟩
    constructor
    · rintro ⟨s,(((⟨h,k⟩|k)|⟨⟨⟨_,_,a,b⟩,h⟩,k⟩)|p)⟩
      · exact ⟨_,k,.one s h (fun e => rotNe (congrArg Prod.snd e)) (.inl rfl)⟩
      · exact ⟨_,k,.one s (nxt _ k) (fun e => jumpNe (congrArg Prod.fst e.symm)) (.inr (.inl rfl))⟩
      · exact ⟨_,k,.one s h (fun e => choNe (congrArg Prod.snd e)) (.inr (.inr ⟨a,b,rfl⟩))⟩
      · obtain ⟨v,k,q⟩ := (recStep s).mp p
        exact ⟨v,k,.more s (.inl rfl) (turn i t) q⟩
    · rintro ⟨v,k,p⟩
      have s := p.ends.1
      refine ⟨s,?_⟩
      cases p with
      | one _ h _ e =>
        rcases e with rfl|rfl|⟨a,b,rfl⟩
        · exact .inl (.inl (.inl ⟨h,k⟩))
        · exact .inl (.inl (.inr k))
        · exact .inl (.inr ⟨⟨⟨ss _ s,ss _ h,a,b⟩,h⟩,k⟩)
      | more _ e d q =>
        rw [changing e d] at q
        exact .inr ((recStep s).mpr ⟨_,k,q⟩)

theorem fit_iff (m : Mask) (U K : Part V) :
    (∀ i, fits (dataOf m U i) (slice K i) (slice K (i+1))) ↔ Kernel U (P m U) K := by
  have eqn (i : B) : fits (dataOf m U i) (slice K i) (slice K (i+1)) ↔
      ∀ t, K (i,t) ↔ U (i,t) ∧ ¬ go (active m U i) (slice K i) (slice K (i+1))
        6 (bit (slice U i)) t = true := by
    simp only [fits,dataOf,List.all_eq_true,ts,List.mem_finRange,forall_const,beq_iff_eq]
    apply forall_congr'
    intro t
    rw [Bool.eq_iff_iff,Bool.and_eq_true,slice_bit,slice_bit,Bool.not_eq_true']
    simp
  have goU (inc : sub K U) (i : B) (t : T) :=
    go_spec m U K i 6 U (bit (slice U i)) ts rfl (fun _ h => h) (slice_bit U i)
      (fun j _ => List.mem_finRange j) (fun _ => inc _) t
  constructor
  · intro h
    have inc : sub K U := fun ⟨i,t⟩ k => (((eqn i).mp (h i) t).mp k).1
    refine ⟨inc,?_,?_⟩
    · rintro ⟨i,t⟩ y _ k n p
      exact (((eqn i).mp (h i) t).mp k).2 ((goU inc i t).mpr ⟨y,n,p⟩)
    · rintro ⟨i,t⟩ u no
      apply (goU inc i t).mp
      exact Classical.byContradiction fun g => no (((eqn i).mp (h i) t).mpr ⟨u,g⟩)
  · intro k i
    apply (eqn i).mpr
    intro t
    rw [goU k.inside]
    constructor
    · intro h
      refine ⟨k.inside _ h,?_⟩
      rintro ⟨y,n,p⟩
      exact k.independent _ _ p.ends.2.2 h n p
    · exact fun h => Classical.byContradiction fun a => h.2 (k.absorbs _ h.1 a)

theorem atIndex {α : Type} [Inhabited α] (f : R → α) (i : R) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_ofFn]

theorem anyRow (f : R → Bool) (y : R) (h : f y) :
    (Array.ofFn f).any id := by
  rw [Array.any_eq_true]
  refine ⟨y.val,by simp,?_⟩
  rw [Array.getElem_ofFn]
  exact h

theorem ok_mk (d : D) (x y : R) : ok (mk d) x y = fits d x y := by
  simp only [ok,mk,atIndex]

theorem source (d : D) (x y : R) (h : fits d x y) : x ∈ (mk d).src := by
  simp only [mk,List.mem_filter,atIndex]
  exact ⟨List.mem_finRange _,anyRow _ y h⟩

theorem solutions_iff (a b c : D) (x y z : R) :
    (x,y,z) ∈ solutions (mk a) (mk b) (mk c) ↔
    fits a x y ∧ fits b y z ∧ fits c z x := by
  simp only [solutions,List.mem_flatMap,ok_mk,List.mem_ite_nil_right,List.mem_map,
    List.mem_filter,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨i,_,j,_,h,k,⟨_,u,v⟩,rfl,rfl,rfl⟩
    exact ⟨h,u,v⟩
  · rintro ⟨h,u,v⟩
    exact ⟨x,source a x y h,y,source b y z u,h,z,⟨source c z x v,u,v⟩,rfl,rfl,rfl⟩

def triples (m : Mask) (U : Part V) :=
  let a := fun i => mk (dataOf m U i)
  solutions (a 0) (a 1) (a 2)
def shape (m : Mask) (U : Part V) :=
  pattern (dataOf m U 0) (dataOf m U 1) (dataOf m U 2)

theorem checked (m : Mask) (U : Part V) : (triples m U).Nodup ∧
    (triples m U).length ≤ 8 ∧ ((triples m U).length = 8 ↔ shape m U) := by
  have member (i : B) : mk (dataOf m U i) ∈ dataRows.map mk :=
    List.mem_map.mpr ⟨_,covered m U i,rfl⟩
  have a := List.all_eq_true.mp computation _ (member 0)
  have b := List.all_eq_true.mp a _ (member 1)
  have c := List.all_eq_true.mp b _ (member 2)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  exact ⟨c.1.1,c.1.2,beq_iff_eq.symm.trans (Bool.eq_iff_iff.mp c.2)⟩

def key (K : Part V) : Triple := (slice K 0,slice K 1,slice K 2)
def unpack (q : Triple) : Part V := fun v =>
  bit (if v.1 = 0 then q.1 else if v.1 = 1 then q.2.1 else q.2.2) v.2
theorem back_key (K : Part V) : unpack (key K) = K := by
  funext ⟨i,t⟩
  have cases3 : i=0 ∨ i=1 ∨ i=2 := (show ∀ j : B, j=0 ∨ j=1 ∨ j=2 by decide) i
  rcases cases3 with rfl|rfl|rfl <;> exact propext (slice_bit K _ t)
theorem key_back (q : Triple) : key (unpack q) = q := by
  apply Prod.ext
  · apply bit_inj
    intro t
    exact Bool.eq_iff_iff.mpr (slice_bit (unpack q) 0 t)
  · apply Prod.ext
    · apply bit_inj
      intro t
      exact Bool.eq_iff_iff.mpr (slice_bit (unpack q) 1 t)
    · apply bit_inj
      intro t
      exact Bool.eq_iff_iff.mpr (slice_bit (unpack q) 2 t)

theorem lists (m : Mask) (U K : Part V) :
    key K ∈ triples m U ↔ Kernel U (P m U) K := by
  unfold key triples
  rw [solutions_iff,← fit_iff]
  constructor
  · rintro ⟨a,b,c⟩ i
    have e : i=0 ∨ i=1 ∨ i=2 := (show ∀ j : B, j=0 ∨ j=1 ∨ j=2 by decide) i
    rcases e with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨h 0,h 1,h 2⟩

def attains (m : Mask) (U : Part V) : Prop :=
  ∃ (i : B) (t : T), (¬leftSide (i,t) ∧ m i (slot t) = true) ∧
    Full U (i+1) ∧ (∀ j, ¬ U (i+2,j)) ∧
    ∀ j, U (i,j) ↔ j=t ∨ j=t+5 ∨ j=t+4 ∨ j=t+3 ∨ (j=t+2 ∧ U (i,t+2))

theorem all_bits (r : R) : r = 63 ↔ ∀ t, bit r t = true :=
  (show ∀ x : R, x = 63 ↔ ∀ t, bit x t = true by decide +kernel) r
theorem no_bits (r : R) : r = 0 ↔ ∀ t, ¬ bit r t = true :=
  (show ∀ x : R, x = 0 ↔ ∀ t, ¬ bit x t = true by decide +kernel) r

theorem shape_spec (m : Mask) (U : Part V) : shape m U ↔ attains m U := by
  let e := fun i => extremal (dataOf m U i) (dataOf m U (i+1)) (dataOf m U (i+2))
  have first : shape m U ↔ ∃ i, e i = true := by
    change (e 0 || e 1 || e 2) = true ↔ _
    simp only [Bool.or_eq_true]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,h⟩
      have a : i=0 ∨ i=1 ∨ i=2 := (show ∀ j : B, j=0 ∨ j=1 ∨ j=2 by decide) i
      rcases a with rfl|rfl|rfl
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
  rw [first]
  apply exists_congr
  intro i
  have rule (x y : Bool) : (x == y) = true ↔ (x = true ↔ y = true) := by decide +revert
  simp only [e,extremal,dataOf,ts,List.any_eq_true,List.all_eq_true,List.mem_finRange,
    true_and,forall_const,Bool.and_eq_true,rule,Bool.or_eq_true,beq_iff_eq,
    all_bits,no_bits,slice_bit,active_bit]
  constructor
  · rintro ⟨⟨a,b⟩,t,⟨_,_,h⟩,v⟩
    exact ⟨t,h,a,b,fun j => by simpa only [or_assoc] using v j⟩
  · rintro ⟨t,h,a,b,v⟩
    refine ⟨⟨a,b⟩,t,⟨(v t).mpr (.inl rfl),(v (t+3)).mpr ?_,h⟩,?_⟩
    · exact .inr (.inr (.inr (.inl rfl)))
    · intro j; simpa only [or_assoc] using v j

-- A bijection to the actual predicate-valued kernels. No identification
-- up to rotations, isomorphism or equal cardinality occurs here.
theorem classification (m : Mask) (U : Part V) :
    ∃ n : Nat, n ≤ 8 ∧ (n = 8 ↔ attains m U) ∧
      ∃ f : Fin n → Part V, Function.Injective f ∧
        ∀ K, Kernel U (P m U) K ↔ ∃ j, f j = K := by
  obtain ⟨nd,le,sharp⟩ := checked m U
  let l := triples m U
  refine ⟨l.length,le,sharp.trans (shape_spec m U),fun j => unpack (l.get j),?_,?_⟩
  · intro i j eq
    have same : l.get i = l.get j :=
      (key_back _).symm.trans ((congrArg key eq).trans (key_back _))
    have ord := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (ord _ _ i.isLt j.isLt a same)
    · exact a
    · exact False.elim (ord _ _ j.isLt i.isLt a same.symm)
  · intro K
    rw [← lists,List.mem_iff_get]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,(congrArg unpack h).trans (back_key K)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j,(key_back _).symm⟩

#print axioms lists
#print axioms shape_spec
#print axioms classification
end
end Spectrum
