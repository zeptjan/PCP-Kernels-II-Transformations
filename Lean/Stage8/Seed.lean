import Delta
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum Stretch.Obstruction Label J E V
variable {h : Nat} {hl : 4 ≤ h} {d : Plan}
def anchor (d : Plan) := m r (d.k r) (Nat.le_refl _)
def beta (d : Plan) := d.ink r (d.k r)
theorem initialPort (d : Plan) : Port (Arc6 d) (anchor d) (beta d) := by
  constructor
  · have ne : 2 ≠ beta d := d.top r
    have sm : beta d ≤ 2 := d.three _ _
    omega
  · intro x col e
    generalize eq : anchor d = y at e
    cases e with
    | beginC f =>
      simp [anchor] at eq
      obtain ⟨rfl,_⟩ := eq; rfl
    | next f i hi =>
      simp [anchor] at eq
      obtain ⟨rfl,rfl⟩ := eq; omega
    | _ => contradiction
  · intro x col e
    generalize eq : anchor d = y at e
    cases e with
    | finish f =>
      simp [anchor] at eq
      obtain ⟨rfl,sz⟩ := eq
      rw [beta,sz,d.bottom]
    | next f i hi =>
      simp [anchor] at eq
      obtain ⟨rfl,sz⟩ := eq
      rw [beta,sz]
    | _ => contradiction

theorem editedPort (d : Plan) : Port (changed d) (anchor d) (beta d) := by
  obtain ⟨hb,into,out⟩ := initialPort d
  refine ⟨hb,?_,?_⟩
  · rintro x col (⟨_,e⟩|⟨_,bad,_⟩)
    · exact into x col e
    · contradiction
  · rintro x col (⟨_,e⟩|⟨bad,_,_⟩)
    · exact out x col e
    · simp [anchor,pivot,endOf] at bad

theorem seedGuard {H : Graph (V (family h hl))}
    (more : ∀ x y, Reach (Arc6 _) PC x y → Reach H PC x y)
    (lim : ∀ y, Reach H PC (endOf _ r) y → bounds r (tag y)) :
    Chain.Guard (Reach H PC) (anchor _) := by
  let d := family h hl
  have ne : d.k r ≠ 0 := by simp [d,family,offset]; omega
  refine ⟨endOf d r,by simp [anchor,endOf]; exact Ne.symm ne,more _ _ (internal ne),?_⟩
  intro y path
  by_cases eq : y = anchor _
  · exact .inl eq
  right
  apply more
  rcases lim y path with yr|yc
  · obtain ⟨i,hi,rfl⟩ := tagM y r yr
    exact Six.around d r rfl (by decide) _ _ _ _ (by rintro e; apply eq; simp [anchor,e])
  · rw [tagJ y c yc]; exact (suffixLeg r _ _).path

theorem seedTally (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    Tally (listAll d) (changed d) (anchor d) (Chain.counts h 0) := by
  let d := family h hl
  let L := listAll d
  let v := anchor d
  let f := fun x : V d => pair x v
  have nd : (yes v (kernels L (changed d))).Nodup :=
    (kernels_unique _ _).sublist List.filter_sublist
  have dm : ((row d p).map f).Nodup := by
    apply map_unique (sectionSpec _ _ _).2.1
    intro x hx z _ eq
    exact leftUnique ((rowTag p x).mp hx) rfl eq
  have size := size_eq nd dm (by
    intro K
    simp only [yes,List.mem_filter,kernels_mem,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨k,hit⟩
      obtain ⟨x,y,xp,yr,rfl⟩ := (classify _).mp k
      rcases hit with eq|eq
      · rw [← eq] at xp; contradiction
      · exact ⟨x,(rowTag p x).mpr xp,by rw [← eq]⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨eachPair ((rowTag p x).mp hx) rfl,.inr rfl⟩)
  have len : (row d p).length = h-1 := by
    have e : (row d p).length = d.k p + 1 := (sectionSpec _ _ _).1
    rw [e]; simp [d,family,offset]; omega
  constructor
  · rw [List.length_map,len] at size; exact size
  · rw [(exactChange h hl).2]
    simp only [Chain.counts,Nat.pow_two]
    conv => lhs; rhs; rw [show h-1=h-2+1 by omega]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
end Amp
