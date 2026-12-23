import Size
namespace Stretch.Six
open J E V Blocks
variable {X : Type}

theorem listBound {l r : List X} (nd : l.Nodup) (inc : l ⊆ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ r := inc List.mem_cons_self
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have sub : xs ⊆ r.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (inc (List.mem_cons_of_mem _ hy))
    have l := ih rest sub
    rw [List.length_erase_of_mem hx] at l
    cases r <;> simp_all

-- Greedy construction on a relation whose arrows strictly lower a natural rank.
theorem ranked (R : Rel X) (f : X → Nat) (fall : ∀ x y, R x y → f y < f x)
    (n : Nat) : ∃ K, On R (fun x => f x < n) K := by
  induction n with
  | zero => exact ⟨fun _ => False,fun _ i => i.elim,fun _ _ i => i.elim,by simp⟩
  | succ n ih =>
    obtain ⟨K,k⟩ := ih
    refine ⟨fun x => K x ∨ (f x = n ∧ ¬Hit R x K),?_,?_,?_⟩
    · intro x m'
      rcases m' with old|⟨eq,_⟩
      · exact Nat.lt_succ_of_lt (k.inside _ old)
      · exact eq ▸ Nat.lt_succ_self _
    · intro x y hx hy r
      have lt := fall x y r
      rcases hx with old|⟨eq,no⟩ <;> rcases hy with y'|⟨ey,_⟩
      · exact k.indep _ _ old y' r
      · have := k.inside _ old; omega
      · exact no ⟨_,y',r⟩
      · omega
    · intro x ht miss
      have h : Hit R x K := by
        by_cases eq : f x = n
        · exact Classical.byContradiction (fun no => miss (.inr ⟨eq,no⟩))
        exact k.abs _ (by omega) (fun i => miss (.inl i))
      obtain ⟨y,v,r⟩ := h
      exact ⟨y,.inl v,r⟩

def levelJ : J → Nat | a => 0 | b => 1 | c => 2
def level {d : Plan} : V d → Nat
  | j s => levelJ s
  | m e i _ => levelJ (dst e) + i + 1

variable {h : Nat} {hl : 4 ≤ h}
theorem ranges (x : V (family h hl)) : level x < 2*h := by
  cases x with
  | j s => cases s <;> simp [level,levelJ] <;> omega
  | m e i hi => have hh : i ≤ h - offset e := hi; cases e <;> simp [level,levelJ,dst,offset] at hh ⊢ <;> omega

theorem fallRaw {x y : V (family h hl)} {col} (r : Arc6 _ x y col) :
    level y + 1 = level x ∨ level y + 1 = level x + h := by
  cases r with
  | cb | ba => exact .inl rfl
  | next | finish => exact .inl rfl
  | beginC e => right; cases e <;> simp [level,levelJ,family,offset,dst,src] <;> omega

def phase (h v : Nat) := if v < h then v else v-h
def shift (h gap v : Nat) := if phase h v < gap then phase h v + h else phase h v

theorem cutStep {x y : V (family h hl)} {col gap} (r : Arc6 _ x y col)
    (lt : gap < h) (off : phase h (level x) ≠ gap) :
    shift h gap (level y) < shift h gap (level x) := by
  have hx := ranges x
  have hy := ranges y
  have raw := fallRaw r
  unfold shift phase at *
  (repeat' split) <;> (try split at off) <;> omega

def induced (G : Graph X) (l : List X) : Graph {x // x ∈ l} :=
  fun x y c' => G x.val y.val c'

theorem descends {G : Graph X} {rank : X → Nat}
    (fall : ∀ x y col, G x y col → rank y < rank x)
    {x y} (r : Reach G PC x y) : rank y < rank x := by
  obtain ⟨xs,out,path,ne,_⟩ := r
  have aux {xs pr o s t} (run : Run G PC pr s xs t o) :
      rank t ≤ rank s ∧ (xs ≠ [] → rank t < rank s) := by
    induction run with
    | nil => simp
    | step edge _ _ ih => have := fall _ _ _ edge; constructor <;> intros <;> omega
  exact (aux path).2 ne

theorem small (l : List (V (family h hl))) (short : l.length < h) :
    ∃ K, Kernel (induced (Arc6 _) l) PC K := by
  let f := fun x : V (family h hl) => phase h (level x)
  have gap : ∃ i, i < h ∧ i ∉ l.map f := by
    apply Classical.byContradiction
    intro no
    have sub : List.range h ⊆ l.map f := by
      intro i hi
      exact Classical.byContradiction (fun miss => no ⟨i,List.mem_range.mp hi,miss⟩)
    have := listBound List.nodup_range sub
    simp at this
    omega
  obtain ⟨i,lt,miss⟩ := gap
  let G := induced (Arc6 (family h hl)) l
  let rank := fun x : {x // x ∈ l} => shift h i (level x.val)
  have fall (x y col) (e : G x y col) : rank y < rank x :=
    cutStep e lt (fun eq => miss (List.mem_map.mpr ⟨x.val,x.property,eq⟩))
  obtain ⟨K,k⟩ := ranked (Reach G PC) rank (fun _ _ => descends fall) (2*h)
  have all (x : {x // x ∈ l}) : rank x < 2*h := by
    have := ranges x.val
    unfold rank shift phase
    split <;> split <;> omega
  exact ⟨K,k.indep,fun x => k.abs x (all x)⟩

theorem unbounded (bnd : Nat) :
    ∃ h, ∃ hl : 4 ≤ h, h%2 = 0 ∧ (¬ ∃ K, Kernel (Arc6 (family h hl)) PC K) ∧
      ∀ l : List (V (family h hl)), l.length ≤ bnd → ∃ K, Kernel (induced (Arc6 _) l) PC K :=
  ⟨2*bnd+4,by omega,by omega,noKernel _,fun l sz => small l (by omega)⟩
end Stretch.Six
