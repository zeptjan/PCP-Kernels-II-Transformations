import CorePCP

/-! Specification lemmas independent of the SAT solver. No length or search
cut-off occurs on the right sides of the path and cycle characterisations. -/
namespace PCP
variable {n : Nat}

theorem length_bound (p xs : List (V n)) (hd : p.Nodup)
    (hm : ∀ x ∈ p, x ∈ xs) : p.length ≤ xs.length := by
  induction p generalizing xs with
  | nil => simp
  | cons a p ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    have hx : a ∈ xs := hm _ (by simp)
    have h := ih (xs.erase a) ht (by
      intro x hxp
      have ne : x ≠ a := by intro e; subst x; exact ha hxp
      exact (List.mem_erase_of_ne ne).mpr (hm x (by simp [hxp])))
    rw [List.length_erase_of_mem hx] at h
    have : 0 < xs.length := List.length_pos_of_mem hx
    simp; omega

theorem directed_iff (g : Graph n) (p : List (V n)) :
    p ∈ directed g ↔ p.Nodup ∧ linked (arc g) p = true := by
  rw [directed,mem_seqs]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simpa using length_bound p (List.finRange n) h.1 (fun x _ => List.mem_finRange x)

theorem reach_iff (g : Graph n) (u v : V n) : reach g u v = true ↔
    ∃ p : List (V n), p.Nodup ∧ linked (arc g) p = true ∧
      u ≠ v ∧ p.head? = some u ∧ p.getLast? = some v ∧ turns g p = true := by
  simp [reach,List.any_eq_true,directed_iff,startsEnds,and_assoc]

-- The first three vertices give an arbitrary turn of the cycle.
-- On a two-cycle the third vertex is the first.
theorem cycles_iff (g : Graph n) : cycles g = true ↔
    ∀ (a b : V n) t, (a::b::t).Nodup → linked (arc g) (a::b::t) = true →
      arc g (t.getLast?.getD b) a = true → g a b ≠ g b (t.headD a) := by
  rw [cycles,List.all_eq_true]
  constructor
  · intro h a b t hd hl he
    have H := h (a::b::t) ((directed_iff _ _).mpr ⟨hd,hl⟩)
    simpa [cycleTest,he] using H
  · intro h p hp
    match p with
    | [] | [_] => rfl
    | a::b::t =>
      obtain ⟨hd,hl⟩ := (directed_iff _ _).mp hp
      cases e : arc g (t.getLast?.getD b) a with
      | false => simp [cycleTest,e]
      | true => simpa [cycleTest,e] using h a b t hd hl e

theorem kernel_iff (g : Graph n) (s : V n → Bool) : IsKernel g s ↔
    (∀ i j, s i = true → s j = true → reach g i j = false) ∧
    (∀ i, s i = false → ∃ j, s j = true ∧ reach g i j = true) := by
  constructor
  · intro h
    constructor
    · intro i j hi hj
      have e := h i
      rw [hi,eq_comm,Bool.not_eq_true',List.any_eq_false] at e
      simpa [hj] using e j (List.mem_finRange _)
    · intro i hi
      have e := h i
      rw [hi,eq_comm,Bool.not_eq_false'] at e
      simpa [List.any_eq_true,verts] using e
  · rintro ⟨h1,h2⟩ i
    cases hi : s i with
    | false =>
      obtain ⟨j,hj,hr⟩ := h2 i hi
      rw [eq_comm,Bool.not_eq_false']
      exact List.any_eq_true.mpr ⟨j,List.mem_finRange _,by simp [hj,hr]⟩
    | true =>
      rw [eq_comm,Bool.not_eq_true',List.any_eq_false]
      intro j _
      cases hj : s j with
      | false => simp
      | true => simp [h1 i j hi hj]
end PCP
