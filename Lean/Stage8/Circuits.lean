import Census
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum
variable {X : Type} {G : Graph X} {x y z v : X} {b n : Nat}
-- Every exit from the new ring returns to its unique attachment vertex.
theorem exitRing {l p q} {i : Fin (n+1)}
    (r : Run (Grow G v b n) AnyTurn p (inr i) l (inl x) q) :
    inl v ∈ l ++ [inl x] ∧ (inl v ∉ l → x = v ∧ q = some b ∧ l.length+i.val=n+1) := by
  induction l generalizing i p with
  | nil => cases r
  | cons a l ih =>
    cases r with
    | step e _ t =>
      cases e with
      | next j lt =>
        obtain ⟨mem,rest⟩ := ih t
        refine ⟨List.mem_cons_of_mem _ mem,fun no => ?_⟩
        obtain ⟨eq,col,len⟩ := rest (fun h => no (List.mem_cons_of_mem _ h))
        exact ⟨eq,col,by simp at len ⊢; omega⟩
      | back =>
        cases t with
        | nil => simp [Nat.add_comm]
        | step => simp

theorem oldPath {l p q}
    (r : Run (Grow G v b n) AnyTurn p (inl x) l (inl y) q)
    (d : (l ++ [inl y]).Nodup) :
    ∃ ys, l = ys.map inl ∧ Run G AnyTurn p x ys y q ∧ (ys ++ [y]).Nodup := by
  induction l generalizing x p with
  | nil => cases r; exact ⟨[],rfl,.nil,by simp⟩
  | cons a l ih =>
    cases r with
    | step e ok t =>
      obtain ⟨miss,nd⟩ := List.nodup_cons.mp d
      cases e with
      | start => exact (miss (exitRing t).1).elim
      | old f =>
        obtain ⟨ys,rfl,r',nd'⟩ := ih t nd
        refine ⟨_::ys,rfl,.step f ok r',List.nodup_cons.mpr ⟨?_,nd'⟩⟩
        simpa using miss

theorem lastArc {Y : Type} {H : Graph Y} {x y z a l q}
    (e : H x y a) (r : Run H AnyTurn (some a) y l z q) :
    ∃ w c, H w z c ∧ q = some c := by
  induction l generalizing x y a with
  | nil => cases r; exact ⟨_,_,e,rfl⟩
  | cons _ _ ih =>
    cases r with
    | step f _ t => exact ih f t

theorem keepGood (hn : 1 ≤ n) (hb : b < 2) (good : Good G PC) :
    Good (Grow G v b n) PC := by
  intro s t c l q e run nd
  cases s with
  | inr i =>
    obtain ⟨w,d,f,rfl⟩ := lastArc e run
    exact turn hn hb f e
  | inl x =>
    cases e with
    | start =>
      obtain ⟨_,rfl,_⟩ := (exitRing run).2 (List.nodup_cons.mp nd).1
      exact (show b ≠ 2 by omega)
    | old f =>
      obtain ⟨ys,rfl,r',d⟩ := oldPath run (by
        rw [simple_end]; exact ⟨(List.nodup_cons.mp nd).2,(List.nodup_cons.mp nd).1⟩)
      exact good _ _ _ _ _ f r' (List.nodup_cons.mpr
        ⟨(simple_end.mp d).2,(simple_end.mp d).1⟩)

def Uniform (G : Graph X) (h : Nat) := ∀ x k, Circuit G x k → k = h

theorem keepLength (old : Uniform G (n+2)) : Uniform (Grow G v b n) (n+2) := by
  intro s k cir
  have atOld (x : X) (c : Circuit (Grow G v b n) (inl x) k) : k = n+2 := by
    obtain ⟨l,q,run,nd,rfl,pos⟩ := c
    cases run with
    | nil => simp at pos
    | step e ok tail =>
      cases e with
      | start =>
        obtain ⟨_,_,len⟩ := (exitRing tail).2 (List.nodup_cons.mp nd).1
        simp at len ⊢; omega
      | old f =>
        obtain ⟨ys,rfl,r',d⟩ := oldPath tail (by
          rw [simple_end]; exact ⟨(List.nodup_cons.mp nd).2,(List.nodup_cons.mp nd).1⟩)
        exact old _ _ ⟨_::ys,_,.step f ok r',List.nodup_cons.mpr
          ⟨(simple_end.mp d).2,(simple_end.mp d).1⟩,by simp,pos⟩
  cases s with
  | inl => exact atOld _ cir
  | inr i =>
    suffices ∀ d j, d+j=n → ∀ hj, Circuit (Grow G v b n) (inr ⟨j,hj⟩) k → k=n+2 by
      exact this (n-i.val) i.val (by omega) _ cir
    intro d
    induction d with
    | zero =>
      intro j eq hj c
      obtain ⟨_,_,e,r⟩ := rotate c
      cases e with
      | next => omega
      | back => exact atOld _ r
    | succ d ih =>
      intro j eq hj c
      obtain ⟨_,_,e,r⟩ := rotate c
      cases e with
      | next => exact ih _ (by omega) _ r
      | back => omega

theorem keepSide (ev : (n+2)%2=0) (bi : Bipartite G) : Bipartite (Grow G v b n) := by
  obtain ⟨f,ok⟩ := bi
  refine ⟨Sum.elim f (fun i => if i.val%2 = 0 then !(f v) else f v),?_⟩
  intro x y c e
  cases e with
  | old h => exact ok _ _ _ h
  | start => simp
  | next i lt =>
    simp only [Sum.elim_inr]
    split <;> split <;> first | omega | simp
  | back => simp [show n%2=0 by omega]

theorem keepPalette (hb : b < 2) (pal : Palette G 3) : Palette (Grow G v b n) 3 := by
  intro x y c e
  cases e with
  | old h => exact pal _ _ _ h
  | start => decide
  | back => omega
  | next i hi =>
    simp only [ink, if_neg (show i ≠ n by omega)]
    split
    · omega
    cases i with
    | zero => exact Nat.lt_trans hb (by decide)
    | succ => exact Nat.lt_succ_of_le (diff _ _).2.2

theorem keepUnique (u : UniqueColour G) : UniqueColour (Grow G v b n) := by
  intro x y c d e f
  cases x with
  | inr => exact (outgoing e).trans (outgoing f).symm
  | inl =>
    cases e with
    | old h => cases f with | old g => exact u _ _ _ _ h g
    | start => cases f; rfl

theorem asymmetric {h} (sz : 3 ≤ h) (u : Uniform G h) {a c} (e : G x y a) (f : G y x c) : False := by
  by_cases eq : x = y
  · subst y
    have := u x 1 ⟨[x],_,.step e trivial .nil,by simp,rfl,by decide⟩
    omega
  have := u x 2 ⟨[x,y],_,.step e trivial (.step f trivial .nil),by simp [eq],rfl,by decide⟩
  omega
end Amp
