import Chains
namespace Stretch.Six
open Obstruction J E V Label
variable {d : Plan} {x y z : V d} {l l' : List Label} {a₁ a₂ b₁ b₂ : Nat}

def Leg (x y : V d) (a₁ a₂ : Nat) (l : List Label) :=
  ∀ pc, OK PC pc a₁ → ∃ xs, Run (Arc6 d) PC pc x xs y (some a₂) ∧ xs ≠ [] ∧
    (xs ++ [y]).Nodup ∧ ∀ t ∈ xs, tag t ∈ l

theorem Leg.path (leg : Leg x y a₁ a₂ l) : Reach (Arc6 d) PC x y := by
  obtain ⟨xs,r,n,k,_⟩ := leg none trivial
  exact ⟨xs,_,r,n,k⟩

theorem joinRun {pc pc' pc'' xs ys} (r : Run (Arc6 d) PC pc x xs y pc')
    (s : Run (Arc6 d) PC pc' y ys z pc'') : Run (Arc6 d) PC pc x (xs ++ ys) z pc'' := by
  induction r with
  | nil => exact s
  | step e t _ ih => exact .step e t (ih s)

theorem Leg.add (left : Leg x y a₁ a₂ l) (right : Leg y z b₁ b₂ l')
    (good : a₂ ≠ b₁) (clear : ∀ i ∈ l, i ∉ tag z :: l') :
    Leg x z a₁ b₂ (l ++ l') := by
  intro pc ok
  obtain ⟨xs,r,n,k,u'⟩ := left _ ok
  obtain ⟨ys,s,_,o,v'⟩ := right (some a₂) good
  refine ⟨_,joinRun r s,by simp [n],?_,?_⟩
  · rw [List.append_assoc]
    apply List.nodup_append.mpr
    refine ⟨(simple_end.mp k).1,o,?_⟩
    rintro t ht _ hw rfl
    apply clear _ (u' _ ht)
    rcases List.mem_append.mp hw with h|h
    · exact List.mem_cons_of_mem _ (v' _ h)
    · simp at h; simp [h]
  · intro t ht
    exact List.mem_append.mpr ((List.mem_append.mp ht).imp (u' t) (v' t))

theorem ba : Leg (d := d) (j b) (j a) 2 2 [B] := by
  intro pc ok
  exact ⟨[j b],.step .ba ok .nil,by simp,by simp,by simp [tag,jl]⟩
theorem cb : Leg (d := d) (j c) (j b) 1 1 [C] := by
  intro pc ok
  exact ⟨[j c],.step .cb ok .nil,by simp,by simp,by simp [tag,jl]⟩

def pos (d : Plan) (e : E) : (i : Nat) → i ≤ d.k e + 1 → V d
  | 0, _ => j (dst e)
  | i+1,h => m e i (by omega)
theorem throughRange (e : E) {i n} (hi : i ≤ d.k e + 1) (h : n ≤ i)
    (pc : Option Nat) (ok : ∀ k, i = k+1 → OK PC pc (d.ink e k)) :
    ∃ xs out, Run (Arc6 d) PC pc (pos d e i hi) xs (pos d e n (by omega)) out ∧
      (xs ++ [pos d e n (by omega)]).Nodup ∧
      (n < i → xs ≠ [] ∧ out = some (d.ink e n)) ∧
      (n = i → out = pc) ∧
      ∀ t ∈ xs, ∃ k hk, t = m e k hk ∧ k < i ∧ n ≤ k := by
  induction i generalizing pc with
  | zero =>
    have eq : n = 0 := by omega
    subst n; exact ⟨[],_,.nil,by simp,by simp,by simp,by simp⟩
  | succ i ih =>
    by_cases eq : n = i + 1
    · subst n; exact ⟨[],_,.nil,by simp,by simp,by simp,by simp⟩
    have ni : n ≤ i := by omega
    have edge : Arc6 d (m e i (by omega)) (pos d e i (by omega)) (d.ink e i) := by
      cases i with
      | zero => rw [d.bottom]; exact .finish e
      | succ k => exact .next e k (by omega)
    obtain ⟨xs,out,r,nd,g,k,memb⟩ := ih (by omega) ni (some (d.ink e i))
      (by rintro v rfl; exact d.turns e v (by omega))
    refine ⟨_,_,.step edge (ok i rfl) r,List.nodup_cons.mpr ⟨?_,nd⟩,?_,by simp [eq],?_⟩
    · intro ht
      rcases List.mem_append.mp ht with ht|ht
      · obtain ⟨v,_,hv,bv,_⟩ := memb _ ht
        cases hv; omega
      · cases n <;> simp [pos] at ht <;> omega
    · intro _
      refine ⟨by simp,?_⟩
      by_cases t : n = i
      · exact (k t).trans (by rw [t])
      · exact (g (by omega)).2
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨_,_,rfl,by omega,by omega⟩
      obtain ⟨v,hv,he,bv,low⟩ := memb _ ht
      exact ⟨v,hv,he,by omega,low⟩

theorem through (e : E) {i n} (hi : i ≤ d.k e + 1) (h : n ≤ i)
    (pc : Option Nat) (ok : ∀ k, i = k+1 → OK PC pc (d.ink e k)) :
    ∃ xs out, Run (Arc6 d) PC pc (pos d e i hi) xs (pos d e n (by omega)) out ∧
      (xs ++ [pos d e n (by omega)]).Nodup ∧
      (n < i → xs ≠ [] ∧ out = some (d.ink e n)) ∧
      (n = i → out = pc) ∧
      ∀ t ∈ xs, ∃ k hk, t = m e k hk ∧ k < i := by
  obtain ⟨xs,o,r',nd,g,k,mem⟩ := throughRange e hi h pc ok
  refine ⟨xs,o,r',nd,g,k,?_⟩
  intro t' ht
  obtain ⟨i',hi',eq,lt,_⟩ := mem _ ht
  exact ⟨i',hi',eq,lt⟩

theorem suffixLeg (e : E) (i : Nat) (h : i ≤ d.k e) :
    Leg (m e i h) (j (dst e)) (d.ink e i) (last e) [el e] := by
  intro pc ok
  obtain ⟨xs,out,r,nd,g,_,mem⟩ := through (d := d) e (i := i+1) (n := 0)
    (by omega) (by omega) pc (by intro k hk; cases hk; exact ok)
  obtain ⟨n,eq⟩ := g (by omega)
  rw [eq,d.bottom] at r
  refine ⟨xs,r,n,nd,?_⟩
  intro v hv
  obtain ⟨k,hk,rfl,_⟩ := mem v hv
  simp [tag]

theorem front (d : Plan) (e : E) (n : Nat) (hn : n ≤ d.k e + 1)
    (neq : pos d e n hn ≠ j (src e)) :
    ∃ out, Leg (j (src e)) (pos d e n hn) (first e) out [jl (src e),el e] ∧
      (n = 0 → out = last e) := by
  obtain ⟨xs,o,r,nd,g,k,mem⟩ := through e (Nat.le_refl (d.k e + 1)) hn
    (some (first e)) (by intro t eq; cases eq; exact d.top e)
  have value : ∃ out, o = some out ∧ (n = 0 → out = last e) := by
    by_cases eq : n = d.k e + 1
    · exact ⟨_,k eq,by omega⟩
    · exact ⟨_,(g (by omega)).2,by intro h; rw [h,d.bottom]⟩
  obtain ⟨o',rfl,zero⟩ := value
  refine ⟨o',?_,zero⟩
  intro pc ok
  refine ⟨_,.step (.beginC e) ok r,by simp,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
  · intro ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨_,_,bad,_⟩ := mem _ ht
      cases bad
    · exact neq (List.mem_singleton.mp ht).symm
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · simp [tag]
    obtain ⟨_,_,rfl,_⟩ := mem v h
    simp [tag]

theorem headLeg (e : E) (i : Nat) (h : i ≤ d.k e) :
    ∃ o, Leg (j (src e)) (m e i h) (first e) o [jl (src e),el e] := by
  obtain ⟨o,leg,_⟩ := front d e (i+1) (by omega) (by simp [pos])
  exact ⟨o,leg⟩

theorem fullLeg (d : Plan) (e : E) (diff : dst e ≠ src e) :
    Leg (d := d) (j (src e)) (j (dst e)) (first e) (last e) [jl (src e),el e] := by
  obtain ⟨o,leg,zero⟩ := front d e 0 (by omega) (by simp [pos,diff])
  rw [zero rfl] at leg
  exact leg
end Stretch.Six
