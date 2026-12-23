import Restored
namespace Stretch.Six
open J E V Obstruction Label
variable {d : Plan} {h : Nat} {hl : 4 ≤ h}

-- Within either petal, reach a different interior directly or across its junction.
theorem around (d : Plan) (e : E) (loop : dst e = src e) (good : last e ≠ first e)
    (i n) (hi : i ≤ d.k e) (hn : n ≤ d.k e) (diff : i ≠ n) :
    Reach (Arc6 d) PC (m e i hi) (m e n hn) := by
  by_cases lt : n < i
  · obtain ⟨_,_,run,nd,g,_,_⟩ := through (d := d) e (i := i+1) (n := n+1)
      (by omega) (by omega) none (by intros; trivial)
    exact ⟨_,_,run,(g (by omega)).1,nd⟩
  obtain ⟨xs,o,run,nd,g,_,mem⟩ := through (d := d) e (i := i+1) (n := 0)
    (by omega) (by omega) none (by intros; trivial)
  obtain ⟨ne,eq⟩ := g (by omega)
  simp only [eq,d.bottom,pos,loop] at run
  obtain ⟨ys,o',tail,dy,_,_,my⟩ := throughRange (d := d) e (i := d.k e+1) (n := n+1)
    (by omega) (by omega) (some (first e)) (by intro k eq; cases eq; exact d.top e)
  have end' : Run (Arc6 d) PC (some (last e)) (j (src e)) (j (src e)::ys) (m e n hn) o' :=
    .step (.beginC e) good tail
  refine ⟨_,_,joinRun run end',by simp,?_⟩
  rw [List.append_assoc]
  have off : j (src e) ∉ ys ++ [m e n hn] := by
    simp only [List.mem_append,List.mem_singleton]
    rintro (t|t)
    · obtain ⟨_,_,bad,_⟩ := my _ t; contradiction
    · contradiction
  refine List.nodup_append.mpr ⟨(simple_end.mp nd).1,List.nodup_cons.mpr ⟨off,dy⟩,?_⟩
  rintro v hv _ hv' rfl
  obtain ⟨a',_,rfl,sm⟩ := mem _ hv
  rcases List.mem_cons.mp hv' with bad|rest
  · contradiction
  rcases List.mem_append.mp rest with mm|same
  · obtain ⟨_,_,eq',_,low⟩ := my _ mm
    cases eq'; omega
  · simp at same; omega

variable {x y : V (family h hl)}
theorem internalPetal {e : E} (petal : e = p ∨ e = r)
    (tx : tag x = el e) (ty : tag y = el e) (ne : x ≠ y) :
    Reach (changed _) PC x y := by
  obtain ⟨i,hi,rfl⟩ := tagM x e tx
  obtain ⟨n,hn,rfl⟩ := tagM y e ty
  apply increased
  exact around _ e (by rcases petal with rfl|rfl <;> rfl)
    (by rcases petal with rfl|rfl <;> decide) _ _ _ _ (by rintro rfl; contradiction)

theorem unchangedBound {e : E} (petal : e = p ∨ e = r)
    (tx : tag x = el e) (path : Reach (changed _) PC x y) : bounds e (tag y) := by
  obtain ⟨i,hi,rfl⟩ := tagM x e tx
  rcases petal with rfl|rfl <;>
    rcases oldOrPivot (by simp [pivot,endOf]) path with path'|bad
  · exact bound path'
  · have := bound bad; simp [tag,bounds,el,pivot,endOf] at this
  · exact bound path'
  · have := bound bad; simp [tag,bounds,el,pivot,endOf] at this

theorem reachR (ty : tag y = R) (np : tag x ≠ P) (ne : x ≠ y) :
    Reach (changed _) PC x y := by
  let d := family h hl
  obtain ⟨n,hn,rfl⟩ := tagM y r ty
  have W' := fullLeg d w (by decide)
  have U' := fullLeg d u (by decide)
  cases x with
  | j s =>
    cases s
    · exact ontoAnyR n hn W' (by decide)
    · exact ontoAnyR n hn U' (by decide)
    · obtain ⟨_,leg⟩ := headLeg r n hn
      exact increased leg.path
  | m e i hi =>
    have L := suffixLeg e i hi
    cases e
    · exact False.elim (np rfl)
    · exact ontoAnyR n hn (L.add U' (by decide) (by simp only [tag]; decide)) (by decide)
    · exact internalPetal (e := r) (.inr rfl) rfl rfl ne
    · exact ontoAnyR n hn ((L.add ba (by decide) (by simp only [tag]; decide)).add W'
        (by decide) (by simp only [tag]; decide)) (by decide)
    · exact ontoAnyR n hn L (by decide)
    · exact ontoAnyR n hn L (by decide)

theorem conflictsC (x : V (family h hl)) (ok : bounds p (tag x)) :
    Reach (changed _) PC (j c) x ∨ Reach (changed _) PC x (j c) := by
  let d := family h hl
  have ca := (cb (d := d)).add ba (by decide) (by simp only [tag]; decide)
  cases x with
  | j s =>
    cases s
    · exact .inl (increased ca.path)
    · exact .inl (increased cb.path)
    · simp [tag,bounds,jl] at ok
  | m e i hi =>
    obtain ⟨_,leg⟩ := headLeg e i hi
    cases e
    · exact .inl (increased (ca.add leg (by decide) (by simp only [tag]; decide)).path)
    · exact .inr (increased ((suffixLeg q i hi).add (fullLeg d u (by decide))
        (by decide) (by simp only [tag]; decide)).path)
    · simp [tag,bounds,el] at ok
    · exact .inl (increased (ca.add leg (by decide) (by simp only [tag]; decide)).path)
    · simp [tag,bounds,el] at ok
    · simp [tag,bounds,el] at ok
end Stretch.Six
