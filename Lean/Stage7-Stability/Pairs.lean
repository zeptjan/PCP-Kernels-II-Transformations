import Paths

namespace Stretch.Pairs
open Point
variable {V : Type} {G : Graph V} {a b : V → Nat}
  {K : V → Prop} {T : Sink G → Prop} {J : Point G → Prop}

theorem link {x y : V} {c} (h : G x y c) (ne : x ≠ y) : Reach G PC x y :=
  ⟨[x],some c,.step h trivial .nil,by simp,by simp [ne]⟩

theorem exit_only (s : Sink G) (z : Point G) :
    Reach (Joined G a b) PC (old s.val) z ↔ z = mate s := by
  constructor
  · obtain ⟨v,hv⟩ := s
    rintro ⟨xs,q,h,ne,d⟩
    cases h with
    | nil => contradiction
    | step e _ tail =>
      cases e with
      | keep f => exact False.elim (hv _ _ f)
      | out =>
        cases tail with
        | nil => rfl
        | step e _ more =>
          cases e with
          | back => cases more <;> simp at d
  · rintro rfl
    exact link (.out s) (by simp)

theorem return_only (s : Sink G) (z : Point G) :
    Reach (Joined G a b) PC (mate s) z ↔ z = old s.val := by
  constructor
  · obtain ⟨v,hv⟩ := s
    rintro ⟨xs,q,h,ne,d⟩
    cases h with
    | nil => contradiction
    | step e _ tail =>
      cases e with
      | back =>
        cases tail with
        | nil => rfl
        | step e _ more =>
          cases e with
          | keep f => exact False.elim (hv _ _ f)
          | out => cases more <;> simp at d
  · rintro rfl
    exact link (.back s) (by simp)

theorem no_sinks (a b : V → Nat) (z : Point G) : ¬ Terminal (Joined G a b) z := by
  intro h
  cases z with
  | mate s => exact h _ _ (.back s)
  | old x =>
    have ht : Terminal G x := fun _ _ f => h _ _ (.keep f)
    exact h _ _ (.out ⟨x,ht⟩)

def Hits (G : Graph V) (K : V → Prop) (x : V) :=
  ∃ y, K y ∧ Reach G PC x y

theorem local_rule :
    Kernel G PC K ↔ ∀ x, K x ↔ ¬ Hits G K x := by
  classical
  constructor
  · intro h x
    constructor
    · rintro k ⟨y,j,r⟩
      exact h.independent x y k j r
    · exact fun n => Classical.byContradiction fun nk => n (h.absorbs x nk)
  · intro h
    exact ⟨fun x y k j r => (h x).mp k ⟨y,j,r⟩,
      fun x nk => Classical.byContradiction fun n => nk ((h x).mpr n)⟩

theorem one_of_pair (h : Kernel (Joined G a b) PC J) (s : Sink G) :
    J (old s.val) ↔ ¬ J (mate s) := by
  simpa [Hits,exit_only] using local_rule.mp h (old s.val)

theorem forced_cut (h : Kernel (Cut G a T) PC K) (v : V) (hv : Terminal G v) :
    K v := by
  apply (local_rule.mp h v).mpr
  rintro ⟨_,_,xs,_,r,ne,_⟩
  cases r with
  | nil => contradiction
  | step f _ _ => exact hv _ _ f.1

def expandK (T : Sink G → Prop) (K : V → Prop) : Point G → Prop
  | old v => K v ∧ ¬ Swapped T v
  | mate s => T s

def pattern (J : Point G → Prop) (s : Sink G) := J (mate s)
def collapse (J : Point G → Prop) (v : V) := Terminal G v ∨ J (old v)

theorem hit_transfer (forced : ∀ v, Terminal G v → K v) {x : V}
    (hx : ¬ Terminal G x) :
    Hits (Joined G a b) (expandK T K) (old x) ↔ Hits (Cut G a T) K x := by
  constructor
  · rintro ⟨z,k,r⟩
    cases z with
    | old v => exact ⟨v,k.1,(unchanged hx k.2).mp r⟩
    | mate s => exact ⟨s.val,forced _ s.property,(exchanged (T := T) (s := s) hx k).mp r⟩
  · rintro ⟨y,k,r⟩
    by_cases sw : Swapped T y
    · obtain ⟨h,t⟩ := sw
      exact ⟨mate ⟨y,h⟩,t,(exchanged (s := ⟨y,h⟩) (b := b) hx t).mpr r⟩
    · exact ⟨old y,⟨k,sw⟩,(unchanged (b := b) hx sw).mpr r⟩

theorem kernel_transfer (forced : ∀ v, Terminal G v → K v) :
    Kernel (Joined G a b) PC (expandK T K) ↔ Kernel (Cut G a T) PC K := by
  classical
  rw [local_rule,local_rule]
  constructor
  · intro h x
    by_cases hx : Terminal G x
    · refine ⟨fun _ => ?_,fun _ => forced x hx⟩
      rintro ⟨_,_,xs,_,r,ne,_⟩
      cases r with
      | nil => contradiction
      | step f _ _ => exact hx _ _ f.1
    · have ns : ¬ Swapped T x := fun ⟨h',_⟩ => hx h'
      have e := h (old x)
      rw [hit_transfer forced hx] at e
      simpa [expandK,ns] using e
  · intro h z
    cases z with
    | old x =>
      by_cases hx : Terminal G x
      · let s : Sink G := ⟨x,hx⟩
        change expandK T K (old s.val) ↔ ¬ Hits _ _ (old s.val)
        simp [Hits,exit_only,expandK,forced _ s.property]
      · have ns : ¬ Swapped T x := fun ⟨h',_⟩ => hx h'
        rw [hit_transfer forced hx]
        simpa [expandK,ns] using h x
    | mate s => simp [Hits,return_only,expandK,forced _ s.property]

theorem undo (h : Kernel (Cut G a T) PC K) : collapse (expandK T K) = K := by
  funext x
  apply propext
  by_cases hx : Terminal G x
  · simp [collapse,hx,forced_cut h x hx]
  · have ns : ¬ Swapped T x := fun ⟨h',_⟩ => hx h'
    simp [collapse,expandK,hx,ns]

theorem redo (h : Kernel (Joined G a b) PC J) : expandK (pattern J) (collapse J) = J := by
  funext z
  apply propext
  cases z with
  | mate => exact Iff.rfl
  | old x =>
    by_cases hx : Terminal G x
    · let s : Sink G := ⟨x,hx⟩
      change expandK (pattern J) (collapse J) (old s.val) ↔ J (old s.val)
      simp [expandK,collapse,s.property,pattern,one_of_pair h s]
    · have ns : ¬ Swapped (pattern J) x := fun ⟨h',_⟩ => hx h'
      simp [collapse,expandK,hx,ns]

theorem up (b : V → Nat) (h : Kernel (Cut G a T) PC K) :
    Kernel (Joined G a b) PC (expandK T K) :=
  (kernel_transfer (forced_cut h)).mpr h

theorem down (h : Kernel (Joined G a b) PC J) :
    Kernel (Cut G a (pattern J)) PC (collapse J) := by
  apply (kernel_transfer (b := b) (K := collapse J) (fun _ t => Or.inl t)).mp
  rwa [redo h]

-- The unfiltered term always embeds, even with no unused colours.
theorem preserve (a b : V → Nat) (h : Kernel G PC K) :
    Kernel (Joined G a b) PC (expandK (fun _ => False) K) := by
  apply up
  have eq : Cut G a (fun _ => False) = G := by
    funext x y c
    simp [Cut,Swapped]
  rwa [eq]
end Stretch.Pairs
