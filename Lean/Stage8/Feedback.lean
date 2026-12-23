import Undirected
import Distances
namespace Stretch.Six
open J E V Obstruction Label
variable {d : Plan} {h : Nat} {hl : 4 ≤ h} {X : Type}

-- A feedback vertex set intersects the source list of every simple cycle.
-- Use threshold 1 for directed graphs and 3 after forgetting orientations.
def Hits (G : Graph X) (minimum : Nat) (S : List X) :=
  ∀ x l out, Run G AnyTurn none x l x out → l.Nodup → minimum ≤ l.length →
  ∃ v ∈ S, v ∈ l

def feedbackNumber (G : Graph X) (minimum n : Nat) :=
  (∃ S, S.Nodup ∧ S.length = n ∧ Hits G minimum S) ∧
  ∀ S, Hits G minimum S → n ≤ S.length

theorem petalHit {S : List (V d)} (hit : Hits (Arc6 d) 1 S)
    (e : E) (loop : src e = dst e) :
    ∃ v ∈ S, tag v = jl (src e) ∨ tag v = el e := by
  obtain ⟨xs,run,_,nd,mem⟩ := suffixLeg e (d.k e) (Nat.le_refl _) (some (first e)) (d.top e)
  have rt : Run (Arc6 d) AnyTurn none (j (src e)) (j (src e)::xs)
      (j (src e)) (some (last e)) := by
    refine .step (.beginC e) trivial ?_
    rw [loop]
    exact forgetTurns run
  have nodup : (j (src e)::xs).Nodup := by
    rw [loop]
    exact List.nodup_cons.mpr ⟨(simple_end.mp nd).2,(simple_end.mp nd).1⟩
  obtain ⟨v,hv,mv⟩ := hit _ _ _ rt nodup (by simp)
  refine ⟨v,hv,?_⟩
  rcases List.mem_cons.mp mv with rfl|mm
  · exact .inl rfl
  exact .inr (List.mem_singleton.mp (mem v mm))

theorem threeNecessary (S : List (V d)) (hit : Hits (Arc6 d) 1 S) :
    3 ≤ S.length := by
  obtain ⟨x,mx,hx⟩ := petalHit hit p rfl
  obtain ⟨y,my,hy⟩ := petalHit hit q rfl
  obtain ⟨z,mz,hz⟩ := petalHit hit r rfl
  simp only [jl,el,src] at hx hy hz
  have nd : [x,y,z].Nodup := by simp; grind
  exact listBound nd (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> assumption)

theorem threeEnough (d : Plan) : Hits (symGraph (Arc6 d)) 3 [j a,j b,j c] := by
  intro x l out run nd len
  have core := cycleCore run len nd
  obtain ⟨e,_,_,m'⟩ := someInterior core
  have mem := (spread core m').1
  exact ⟨j (src e),by cases e <;> simp [src],mem⟩

theorem alsoDirected {S : List (V (family h hl))}
    (hit : Hits (symGraph (Arc6 _)) 3 S) : Hits (Arc6 _) 1 S := by
  intro x l o run nd pos'
  have eq := uniform h hl x (n := l.length) ⟨l,o,run,nd,rfl,pos'⟩
  exact hit _ _ _ (symmetricRun run) nd (by omega)

theorem feedback (h) (hl : 4 ≤ h) :
    feedbackNumber (Arc6 (family h hl)) 1 3 ∧
    feedbackNumber (symGraph (Arc6 (family h hl))) 3 3 := by
  have hit := threeEnough (family h hl)
  exact ⟨⟨⟨_,by simp,rfl,alsoDirected hit⟩,threeNecessary⟩,
    ⟨⟨_,by simp,rfl,hit⟩,fun S g => threeNecessary S (alsoDirected g)⟩⟩
end Stretch.Six
