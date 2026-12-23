import Amplification
namespace Amp
open Stretch Stretch.Six Stretch.Pairs
variable {X : Type} {G H : Graph X} {h : Nat}

def grid (S T : List X) := S.flatMap fun s => T.map (Prod.mk s)
theorem gridSpec (S T : List X) (ds : S.Nodup) (dt : T.Nodup) :
    (grid S T).Nodup ∧ (grid S T).length = S.length * T.length ∧
    ∀ x y, (x,y) ∈ grid S T ↔ x ∈ S ∧ y ∈ T := by
  unfold grid
  induction S with
  | nil => simp
  | cons a S ih =>
    obtain ⟨miss,d⟩ := List.nodup_cons.mp ds
    obtain ⟨nd,len,mem⟩ := ih d
    rw [List.flatMap_cons,List.nodup_append,List.length_append,len,List.length_map,
      List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine ⟨⟨map_unique dt _ (by simp),nd,?_⟩,rfl,?_⟩
    · rintro z hz _ h rfl
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
      exact miss ((mem _ _).mp h).1
    · intro x y
      rw [List.mem_append,mem,List.mem_cons]
      simp only [List.mem_map,Prod.mk.injEq]
      grind

def Differences (G H : Graph X) (m : Nat) :=
  ∃ D : List (X × X), D.Nodup ∧ D.length = m ∧
    ∀ x y, (x,y) ∈ D ↔ Reach H PC x y ∧ ¬Reach G PC x y

theorem exactDelta (loc : Locality G H h) : Differences G H ((2*h-3)*(h-1)) := by
  obtain ⟨_,S,T,ds,dt,ls,lt,rect⟩ := loc
  obtain ⟨nd,len,mem⟩ := gridSpec S T ds dt
  exact ⟨_,nd,by rw [len,ls,lt],fun x y => (mem x y).trans (rect x y).symm⟩

def total (h k : Nat) := (Chain.counts h k).1 + (Chain.counts h k).2
theorem recurrence (h k : Nat) : total h (k+2) = (h-2)*total h (k+1) + total h k := by
  simp only [total,Chain.counts,Nat.mul_add]
  omega

theorem squares (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 17+3*k ∧ Restricted G 4 ∧ Restricted H 4 ∧
      Edit G H ∧ Locality G H 4 ∧ Differences G H 15 ∧
      countK L G = 0 ∧ countK L H = total 4 k ∧ 6*2^k ≤ countK L H := by
  obtain ⟨X,L,G,H,sz,g,d,e,loc,none,exactCount,low⟩ := exponentialEdit 4 (by decide) k
  exact ⟨X,L,G,H,sz,g,d,e,loc,exactDelta loc,none,exactCount,low⟩

theorem example77 :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 77 ∧ Restricted G 4 ∧ Restricted H 4 ∧
      Edit G H ∧ Locality G H 4 ∧ Differences G H 15 ∧
      countK L G = 0 ∧ countK L H = 395508969 := by
  obtain ⟨X,L,G,H,sz,g,d,e,loc,diff,none,num,_⟩ := squares 20
  have val : total 4 20 = 395508969 := by decide +kernel
  exact ⟨X,L,G,H,sz,g,d,e,loc,diff,none,num.trans val⟩
end Amp
#print axioms Amp.exactDelta
#print axioms Amp.recurrence
#print axioms Amp.squares
#print axioms Amp.example77
