import Surface
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum Stretch.Obstruction Label J E V
variable {d : Plan} {h : Nat} {hl : 4 ≤ h}

theorem fromC {x : V d} (e : Arc6 d (j c) x 2) : tag x = R := by
  generalize eq : (j c : V d) = z at e
  generalize eq' : (2 : Nat) = a at e
  cases e with
  | beginC f => cases f <;> first | rfl | contradiction
  | _ => simp_all

variable {x y : V (family h hl)}
theorem outsideR {l pc out} (run : Run (changed _) PC pc x l y out)
    (nd : (l ++ [y]).Nodup) (notR : tag y ≠ R)
    {old} (prev : Arrived x old) (match' : Matches x old pc) :
    ∃ q, Run (Arc6 _) PC old x l y q := by
  induction run generalizing old with
  | nil => exact ⟨_,.nil⟩
  | @step s t k pc l z o e ok tail ih =>
    obtain ⟨a,f,m'⟩ := backwardEdge e
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨q,r'⟩ := ih rest notR (.inr ⟨_,_,f,rfl⟩) m'
    refine ⟨q,.step f ?_ r'⟩
    rcases match' with rfl|⟨rfl,rfl,rfl⟩
    · rcases m' with eq|⟨_,eq,_⟩
      · cases eq; exact ok
      · cases eq
        rcases prev with rfl|⟨v,k',a',rfl⟩
        · trivial
        have pp : s = pivot _ := by
          rcases e with ⟨_,g⟩|⟨eq,_,_⟩
          · have same := unique _ _ _ _ _ f g
            subst k
            simp_all [Matches]
          · exact eq
        subst s
        rw [pivotIncoming a']; exact (show (1:Nat) ≠ 2 by decide)
    · change 2 ≠ a
      intro eq
      subst a
      have tr := fromC f
      have tz : Reach (changed _) PC t z := by
        cases tail with
        | nil => contradiction
        | step g _ t' => exact ⟨_,_,.step g trivial t',by simp,rest⟩
      have cz := (unchangedBound (e := r) (.inr rfl) tr tz).resolve_left notR
      exact miss (List.mem_append.mpr (.inr (List.mem_singleton.mpr (tagJ _ c cz).symm)))

theorem already {x y : V (family h hl)} (ty : tag y = R)
    (no : ¬(tag x = Q ∨ tag x = U)) (path : Reach (changed _) PC x y) :
    Reach (Arc6 _) PC x y := by
  let d := family h hl
  obtain ⟨i,hi,rfl⟩ := tagM y r ty
  obtain ⟨o,head'⟩ := headLeg (d := d) r i hi
  have wa := (fullLeg d w (by decide)).add head' (by decide) (by simp [tag]; decide)
  have wb := (ba (d := d)).add wa (by decide) (by simp [tag]; decide)
  cases x with
  | j s =>
    cases s
    · exact wa.path
    · exact wb.path
    · exact head'.path
  | m e j hj =>
    cases e with
    | p =>
      have := unchangedBound (e := p) (.inl rfl) rfl path
      simp [bounds,tag,el] at this
    | q => exact (no (.inl rfl)).elim
    | u => exact (no (.inr rfl)).elim
    | r =>
      exact Six.around d r rfl (by decide) _ _ _ _ (by
        rintro rfl; exact Fibre.irreflexive path)
    | t => exact ((suffixLeg t j hj).add wb (by decide) (by simp [tag]; decide)).path
    | w => exact ((suffixLeg w j hj).add head' (by decide) (by simp [tag]; decide)).path

theorem rectangle (x y : V (family h hl)) :
    (Reach (changed _) PC x y ∧ ¬ Reach (Arc6 _) PC x y) ↔
    (tag x = Q ∨ tag x = U) ∧ tag y = R := by
  constructor
  · rintro ⟨path,miss⟩
    have yr : tag y = R := by
      apply Classical.byContradiction; intro bad
      obtain ⟨l,q,run,pos,nd⟩ := path
      obtain ⟨_,r⟩ := outsideR run nd bad (.inl rfl) (.inl rfl)
      exact miss ⟨_,_,r,pos,nd⟩
    exact ⟨Classical.byContradiction fun no => miss (already yr no path),yr⟩
  · rintro ⟨src',yr⟩
    refine ⟨reachR yr (by rcases src' with a|a <;> simp [a])
      (by rintro rfl; simp [yr] at src'),?_⟩
    rcases src' with a|a
    · obtain ⟨_,_,rfl⟩ := tagM x q a
      intro old; have := bound old; simp [bounds,yr] at this
    · obtain ⟨_,_,rfl⟩ := tagM x u a
      intro old; have := bound old; simp [bounds,yr] at this
end Amp
