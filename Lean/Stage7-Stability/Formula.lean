import Stabilize
namespace Stretch.Fibre
open Pairs
open scoped Classical
noncomputable section
variable {V W U : Type} {G : Graph V} {f : W → V} {g : U → V} {v : V}

theorem kernel_iff (s : Split G f v) (two : Two f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (J : W → Prop) :
    Kernel (splitGraph G f) PC J ↔ RouteKernel G v (imageK f J) ∧ AtMostOne f J := by
  constructor
  · intro k
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro _ _ ⟨x,i,rfl⟩ ⟨y,j,rfl⟩ r
      have ne : f x ≠ f y := r.1
      exact k.independent x y i j ((reach_iff s two ne).mpr r)
    · intro a na
      obtain ⟨x,rfl⟩ := s.onto a
      obtain ⟨y,j,r⟩ := k.absorbs x (fun i => na ⟨x,i,rfl⟩)
      exact ⟨f y,⟨y,j,rfl⟩,project_route s (fun e => na ⟨y,j,e.symm⟩) r⟩
    · intro x y i j eq
      exact Classical.byContradiction fun ne =>
        k.independent x y i j (same_fibre s st other h ne eq)
  · rintro ⟨k,o⟩
    constructor
    · intro x y i j r
      by_cases e : f x = f y
      · have := o x y i j e
        subst y
        exact irreflexive r
      · exact k.independent _ _ ⟨x,i,rfl⟩ ⟨y,j,rfl⟩ (project_route s e r)
    · intro x nx
      by_cases m : imageK f J (f x)
      · obtain ⟨y,j,eq⟩ := m
        exact ⟨y,j,same_fibre s st other h (fun e => nx (e.symm ▸ j)) eq.symm⟩
      · obtain ⟨_,⟨y,j,rfl⟩,r⟩ := k.absorbs (f x) m
        exact ⟨y,j,(reach_iff s two (fun e => m ⟨y,j,e.symm⟩)).mpr r⟩

def stableKs (L : Listing V) (G : Graph V) (v : V) :=
  (subsets L.items).filter fun K => decide (RouteKernel G v K)

theorem stable_mem (L : Listing V) (K : V → Prop) :
    K ∈ stableKs L G v ↔ RouteKernel G v K := by
  simp [stableKs,subsets_mem,L.full]

theorem stable_unique (L : Listing V) (G : Graph V) (v : V) :
    (stableKs L G v).Nodup :=
  (subsets_unique L.unique).sublist List.filter_sublist

theorem contain_eq (L : Listing V) (G : Graph V) (v : V) :
    contain (stableKs L G v) v = contain (kernels L G) v := by
  apply size_eq ((stable_unique L G v).sublist List.filter_sublist)
    ((kernels_unique L G).sublist List.filter_sublist)
  intro K
  by_cases kv : K v
  · simp [stable_mem,kernels_mem,kv,containing_iff kv]
  · simp [kv]

theorem two_of_length (M : Listing W) (n : 2 ≤ (copies M f v).length) : Two f v := by
  have nd : (copies M f v).Nodup := M.unique.sublist List.filter_sublist
  cases e : copies M f v with
  | nil => simp [e] at n
  | cons a l =>
    cases l with
    | nil => simp [e] at n
    | cons b bs =>
      rw [e] at nd
      refine ⟨a,b,(copies_mem M a).mp ?_,(copies_mem M b).mp ?_,?_⟩
      · simp [e]
      · simp [e]
      · exact fun h => (List.nodup_cons.mp nd).1 (by simp [h])

theorem count_general (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (L : Listing V) (M : Listing W) (n : 2 ≤ (copies M f v).length) :
    countK M (splitGraph G f) =
      omitting (stableKs L G v) v + (copies M f v).length * contain (kernels L G) v := by
  rw [← contain_eq,← total]
  apply size_eq (kernels_unique _ _) (all_unique s M (stable_unique L G v))
  intro J
  rw [kernels_mem,kernel_iff s (two_of_length M n) st other h,List.mem_flatMap]
  constructor
  · rintro ⟨k,o⟩
    exact ⟨_,(stable_mem L _).mpr k,(choices_iff s M _ _).mpr ⟨rfl,o⟩⟩
  · rintro ⟨K,m,j⟩
    obtain ⟨rfl,o⟩ := (choices_iff s M K J).mp j
    exact ⟨(stable_mem L _).mp m,o⟩

-- M presents the m-copy graph, N presents the two-copy graph.
theorem stability (s : Split G f v) (t : Split G g v) (st : Strong G)
    (other : ∃ u, v ≠ u) (h : Good G PC) (L : Listing V) (M : Listing W) (N : Listing U)
    (m : Nat) (hm : 2 ≤ m) (fm : (copies M f v).length = m)
    (g2 : (copies N g v).length = 2) :
    countK M (splitGraph G f) = countK N (splitGraph G g) +
      (m - 2) * contain (kernels L G) v := by
  rw [count_general s st other h L M (by omega),count_general t st other h L N (by omega),
    fm,g2,Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hm]

-- A zero count at two copies stays zero for every m >= 2.
theorem zero_iff (s : Split G f v) (t : Split G g v) (st : Strong G)
    (other : ∃ u, v ≠ u) (h : Good G PC) (L : Listing V) (M : Listing W) (N : Listing U)
    (fm : 2 ≤ (copies M f v).length) (g2 : (copies N g v).length = 2) :
    countK M (splitGraph G f) = 0 ↔ countK N (splitGraph G g) = 0 := by
  rw [count_general s st other h L M fm,count_general t st other h L N (by omega),g2]
  have nz : (copies M f v).length ≠ 0 := by omega
  simp [Nat.add_eq_zero_iff,Nat.mul_eq_zero,nz]
end
end Stretch.Fibre
