import Width
import Small
namespace Stretch.Six
open J E V
variable {X : Type} {d : Plan} {l : List (V d)}

-- In a finite simple undirected graph the girth is the minimum size of a
-- nonempty set of minimum internal degree at least two. A shortest cycle
-- supplies such a set. A longest simple path in any such set closes a cycle.
def Core (G : Graph X) (xs : List X) :=
  xs ≠ [] ∧ ∀ x ∈ xs, ∃ y ∈ xs, ∃ z ∈ xs, y ≠ z ∧ Adj G x y ∧ Adj G x z

def before (d : Plan) (e : E) (i : Nat) : V d :=
  if h : i < d.k e then m e (i+1) h else j (src e)

theorem near {e i} {hi : i ≤ d.k e} {z : V d}
    (adj : Adj (Arc6 d) (m e i hi) z) :
    z = before d e i ∨ z = pos d e i (by omega) := by
  rcases adj with ⟨_,a'⟩|⟨_,a'⟩
  · right; cases a' <;> rfl
  · left; cases a' with
    | beginC => simp [before]
    | next _ _ h => simp [before,show i < d.k e from h]

theorem both (core : Core (Arc6 d) l) {e i} {hi : i ≤ d.k e}
    (mem : m e i hi ∈ l) :
    before d e i ∈ l ∧ pos d e i (by omega) ∈ l := by
  obtain ⟨y,my,z,mz,ne,ay,az⟩ := core.2 _ mem
  have := near ay
  have := near az
  grind

theorem spread (core : Core (Arc6 d) l) {e i} {hi : i ≤ d.k e}
    (mem : m e i hi ∈ l) :
    j (src e) ∈ l ∧ j (dst e) ∈ l ∧ row d e ⊆ l := by
  let rec up (n : Nat) (hn : n ≤ d.k e) (present : m e n hn ∈ l) :
      m e (d.k e) (Nat.le_refl _) ∈ l := by
    by_cases eq : n = d.k e
    · subst n; exact present
    have lt : n < d.k e := by omega
    have inc := (both core present).1
    rw [before,dif_pos lt] at inc
    exact up (n+1) lt inc
  termination_by d.k e - n
  have top := up i hi mem
  have first := (both core top).1
  simp [before] at first
  have lower (n : Nat) (hn : n ≤ d.k e) (present : m e n hn ∈ l) :
      j (dst e) ∈ l ∧ sectionList d e (n+1) (by omega) ⊆ l := by
    induction n with
    | zero =>
      have last' := (both core present).2
      exact ⟨last',by simp [sectionList,present]⟩
    | succ n ih =>
      obtain ⟨tail,inc⟩ := ih (by omega) (both core present).2
      refine ⟨tail,?_⟩
      rw [sectionList]
      intro x hx
      exact (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ present) (fun m' => inc m')
  exact ⟨first,lower _ _ top⟩

theorem jj {s t' : J} (a' : Adj (Arc6 d) (j s) (j t')) :
    (s = a ∧ t' = b) ∨ (s = b ∧ t' = a) ∨ (s = b ∧ t' = c) ∨ (s = c ∧ t' = b) := by
  rcases a' with ⟨_,k⟩|⟨_,k⟩ <;> cases k <;> simp

theorem someInterior (core : Core (Arc6 d) l) :
    ∃ e i hi, m e i hi ∈ l := by
  apply Classical.byContradiction
  intro miss
  have old (x) (hx : x ∈ l) : ∃ s, x = j s := by
    cases x with
    | j s => exact ⟨s,rfl⟩
    | m e i hi => exact False.elim (miss ⟨_,_,_,hx⟩)
  have must (s) (hs : j s ∈ l) : s = b := by
    obtain ⟨y,my,z,mz,ne,ay,az⟩ := core.2 _ hs
    obtain ⟨u',rfl⟩ := old _ my
    obtain ⟨v',rfl⟩ := old _ mz
    have := jj ay
    have := jj az
    grind
  obtain ⟨v,hv⟩ : ∃ v, v ∈ l := by cases l <;> simp_all [Core]
  obtain ⟨s,rfl⟩ := old v hv
  obtain ⟨y,my,z,mz,ne,_,_⟩ := core.2 _ hv
  obtain ⟨u',rfl⟩ := old _ my
  obtain ⟨v',rfl⟩ := old _ mz
  exact ne (congrArg j ((must _ my).trans (must _ mz).symm))

theorem notW {z : V d} (adj : Adj (Arc6 d) (j a) z)
    (ne : z ≠ m w (d.k w) (Nat.le_refl _)) :
    z ≠ j a ∧ z ≠ j c ∧ z ∉ row d w := by
  have spec := sectionSpec (d := d) w (d.k w+1) (Nat.le_refl _)
  cases z with
  | j s =>
    have := jj adj
    have := spec.2.2.1 s
    unfold row
    grind
  | m f i hi =>
    have k := near (Or.symm adj)
    have nf : f ≠ w := by
      rintro rfl
      cases i <;> simp [pos,before,src,dst] at k ne <;> apply ne <;> omega
    exact ⟨by simp,by simp,fun g => nf ((spec.2.2.2 _ _ _).mp g).1⟩

theorem girthBound (h : Nat) (hl : 4 ≤ h) (xs : List (V (family h hl)))
    (core : Core (Arc6 _) xs) : h ≤ xs.length := by
  let d := family h hl
  obtain ⟨e,i,hi,mem⟩ := someInterior core
  obtain ⟨s',t',inc⟩ := spread core mem
  have prop := sectionSpec (d := d) e (d.k e+1) (Nat.le_refl _)
  have len : (row d e).length = h - offset e + 1 := prop.1
  have nd : (row d e).Nodup := prop.2.1
  have off (z) : j z ∉ row d e := prop.2.2.1 z
  have bound1 : (j (src e)::row d e).length ≤ xs.length := by
    apply listBound (List.nodup_cons.mpr ⟨off _,nd⟩)
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ s') (fun hz => inc hz)
  simp only [List.length_cons,len] at bound1
  by_cases eq : src e = dst e
  · have of2 : offset e = 2 := by cases e <;> first | rfl | contradiction
    omega
  have nd2 : (j (src e)::j (dst e)::row d e).Nodup := by simp [eq,off,nd]
  have sub2 : j (src e)::j (dst e)::row d e ⊆ xs := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact s'
    rcases List.mem_cons.mp hx with rfl|hx
    · exact t'
    exact inc hx
  have bound2 := listBound nd2 sub2
  simp only [List.length_cons,len] at bound2
  by_cases ew : e = w
  · subst e
    obtain ⟨y,my,z,mz,ne,ay,az⟩ := core.2 _ s'
    have extra : ∃ v ∈ xs, v ∉ j (src w)::j (dst w)::row d w := by
      by_cases ytop : y = m w (d.k w) (Nat.le_refl _)
      · obtain ⟨i1,i2,i3⟩ := notW az (fun hz => ne (ytop.trans hz.symm))
        exact ⟨z,mz,by simp [src,dst,i1,i2]; exact i3⟩
      obtain ⟨i1,i2,i3⟩ := notW ay ytop
      exact ⟨y,my,by simp [src,dst,i1,i2]; exact i3⟩
    obtain ⟨v,mv,hv⟩ := extra
    have bound3 := listBound (r := xs) (List.nodup_cons.mpr ⟨hv,nd2⟩)
      (by intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact mv; exact sub2 hx)
    simp only [List.length_cons,len,offset] at bound3
    omega
  have of3 : offset e ≤ 3 := by cases e <;> first | decide | contradiction
  omega

theorem corePetal (h : Nat) (hl : 4 ≤ h) :
    ∃ xs : List (V (family h hl)), xs.Nodup ∧ xs.length = h ∧ Core (Arc6 _) xs := by
  let d := family h hl
  have kp : d.k p = h-2 := rfl
  have spec := sectionSpec (d := d) p (d.k p+1) (Nat.le_refl _)
  have len : (row d p).length = d.k p+1 := spec.1
  have mem (i hi) : m p i hi ∈ j a :: row d p :=
    List.mem_cons_of_mem _ ((spec.2.2.2 _ _ hi).mpr ⟨rfl,by omega⟩)
  refine ⟨j a :: row d p,List.nodup_cons.mpr ⟨spec.2.2.1 _,spec.2.1⟩,
    by rw [List.length_cons,len]; omega,by simp,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · refine ⟨_,mem (d.k p) (Nat.le_refl _),_,mem 0 (Nat.zero_le _),?_,
      .inl ⟨_,.beginC p⟩,.inr ⟨_,.finish p⟩⟩
    simp; omega
  cases x with
  | j s => exact False.elim (spec.2.2.1 s hx)
  | m e i hi =>
    have eq := ((spec.2.2.2 e i hi).mp hx).1
    subst e
    change i ≤ d.k p at hi
    refine ⟨before d p i,?_,pos d p i (Nat.le.step hi),?_,?_,.inr ?_,.inl ?_⟩
    · unfold before; split
      · exact mem _ _
      · exact List.mem_cons_self
    · cases i
      · exact List.mem_cons_self
      · exact mem _ _
    · cases i <;> unfold before <;> split <;> simp [pos] <;> omega
    · unfold before
      split
      · rename_i lt; exact ⟨_,.next p i lt⟩
      · have eq : i = d.k p := by omega
        subst i; exact ⟨_,.beginC p⟩
    · cases i with
      | zero => exact ⟨_,.finish p⟩
      | succ n => exact ⟨_,.next p n hi⟩
end Stretch.Six
