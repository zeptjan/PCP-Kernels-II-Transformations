import CheckCycles
namespace Stretch.Six
open Obstruction J E V Fibre
variable {d : Plan} {x y z : V d} {l : List Label} {a₁ a₂ b₁ b₂ : Nat}

-- A walk fragment with known first and last colours.
def Trip (x y : V d) (a₁ a₂ : Nat) :=
  ∀ pc, OK PC pc a₁ → ∃ xs, Run (Arc6 d) PC pc x xs y (some a₂) ∧ xs ≠ []
theorem Leg.trip (p' : Leg x y a₁ a₂ l) : Trip x y a₁ a₂ := by
  intro prev ok
  obtain ⟨xs,r',ne,_⟩ := p' prev ok
  exact ⟨_,r',ne⟩
theorem Trip.add (left : Trip x y a₁ a₂) (right : Trip y z b₁ b₂) (ok : a₂ ≠ b₁) :
    Trip x z a₁ b₂ := by
  intro prev fit
  obtain ⟨_,r',n⟩ := left prev fit
  obtain ⟨_,s',_⟩ := right (some a₂) ok
  exact ⟨_,joinRun r' s',by simp [n]⟩
theorem petalQ (d : Plan) : Trip (d := d) (j b) (j b) 1 2 := by
  intro prev ok
  obtain ⟨xs,r',_⟩ := (suffixLeg q _ (Nat.le_refl (d.k q))).trip (some (first q)) (d.top q)
  exact ⟨_,.step (.beginC q) ok r',by simp⟩

def Walk (d : Plan) (x y : V d) :=
  ∃ xs o, Run (Arc6 d) PC none x xs y o ∧ xs ≠ []
theorem Trip.walk (trip : Trip x y a₁ a₂) : Walk d x y := by
  obtain ⟨xs,r',n⟩ := trip none trivial
  exact ⟨_,_,r',n⟩
theorem toC (d : Plan) (x : V d) (ne : x ≠ j c) : Walk d x (j c) := by
  have W := (fullLeg d w (by decide)).trip
  have U := (fullLeg d u (by decide)).trip
  have T := (fullLeg d t (by decide)).trip
  cases x with
  | j s =>
    cases s
    · exact W.walk
    · exact U.walk
    · contradiction
  | m e i hi =>
    have L := (suffixLeg e i hi).trip
    cases e
    · exact (((L.add T (by decide)).add (petalQ d) (by decide)).add U (by decide)).walk
    · exact (L.add U (by decide)).walk
    · exact L.walk
    · exact ((L.add ba.trip (by decide)).add W (by decide)).walk
    · exact L.walk
    · exact L.walk

-- Independence is between distinct vertices, so suppress walk loops.
theorem walkKernel (d : Plan) :
    Blocks.All (fun x y => x ≠ y ∧ Walk d x y) (fun x => x = j c) := by
  refine ⟨fun _ _ => trivial,?_,fun x _ ne => ⟨j c,rfl,ne,toC d x ne⟩⟩
  rintro _ _ rfl rfl h
  exact h.1 rfl

theorem separation (d : Plan) :
    Blocks.All (fun x y => x ≠ y ∧ Walk d x y) (fun x => x = j c) ∧
    ¬ ∃ K, Kernel (Arc6 d) PC K := ⟨walkKernel d,noKernel d⟩

def Conn (x y : V d) :=
  ∃ xs o, Run (Arc6 d) AnyTurn none x xs y o ∧ (xs ++ [y]).Nodup
theorem Conn.same (x : V d) : Conn x x := ⟨[],_,.nil,by simp⟩

theorem Conn.drop {xs pr out} (r' : Run (Arc6 d) AnyTurn pr x xs y out)
    (nd : (xs ++ [y]).Nodup) (mem : z ∈ xs ++ [y]) : Conn z y := by
  induction r' with
  | nil => simp at mem; subst z; exact same _
  | step edge _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|h'
    · exact ⟨_,_,.step edge trivial ‹_›,nd⟩
    · exact ih (List.nodup_cons.mp nd).2 h'

theorem Conn.pre {col} (edge : Arc6 d x y col) (conn : Conn y z) : Conn x z := by
  obtain ⟨xs,out,r',nd⟩ := conn
  by_cases hit : x ∈ xs ++ [z]
  · exact drop r' nd hit
  have tail : ∃ o, Run (Arc6 d) AnyTurn (some col) y xs z o := by
    cases r' with
    | nil => exact ⟨_,.nil⟩
    | step e _ rest => exact ⟨_,.step e trivial rest⟩
  obtain ⟨_,t'⟩ := tail
  exact ⟨_,_,.step edge trivial t',List.nodup_cons.mpr ⟨hit,nd⟩⟩
theorem Conn.extend {xs pr out} (r' : Run (Arc6 d) PC pr x xs y out) (conn : Conn y z) :
    Conn x z := by
  induction r' with
  | nil => exact conn
  | step edge _ _ ih => exact pre edge (ih conn)
theorem Conn.trans (p' : Conn x y) (q' : Conn y z) : Conn x z := by
  obtain ⟨_,_,run,nd⟩ := p'
  generalize hpc : (none : Option Nat) = pr at run
  clear hpc nd
  induction run with
  | nil => exact q'
  | step edge _ _ ih => exact pre edge (ih q')
theorem strong (d : Plan) : Strong (Arc6 d) := by
  intro x y ne
  have to : Conn x (j c) := by
    by_cases eq : x = j c
    · exact eq ▸ Conn.same x
    obtain ⟨_,_,run,_⟩ := toC d x eq
    exact Conn.extend run (Conn.same _)
  have fromJ (s : J) : Conn (d := d) (j c) (j s) := by
    cases s
    · exact Conn.pre .cb (Conn.pre .ba (Conn.same _))
    · exact Conn.pre .cb (Conn.same _)
    · exact Conn.same _
  have back : Conn (j c) y := by
    cases y with
    | j s => exact fromJ s
    | m e i hi =>
      obtain ⟨_,leg⟩ := headLeg e i hi
      obtain ⟨_,_,run,_,_⟩ := leg.path
      exact (fromJ _).trans (Conn.extend run (Conn.same _))
  obtain ⟨xs,out,run,nd⟩ := to.trans back
  refine ⟨_,_,run,?_,nd⟩
  intro he
  subst xs
  cases run
  contradiction

def bit : J → Nat | a | c => 0 | b => 1
def colourSide : V d → Nat
  | j s => bit s
  | m e n _ => bit (dst e) + n + 1

theorem evenBipartite (h : Nat) (hl : 4 ≤ h) (ev : h % 2 = 0) :
    Bipartite (Arc6 (family h hl)) := by
  refine ⟨fun x => decide (colourSide x % 2 = 1),?_⟩
  intro x y col edge
  simp only [ne_eq,decide_eq_decide]
  cases edge with
  | cb | ba => simp [colourSide,bit]
  | beginC e => cases e <;> simp [colourSide,family,offset,src,dst,bit] <;> omega
  | finish e => simp only [colourSide]; omega
  | next => simp only [colourSide]; omega

theorem noLoop (d : Plan) (x c') : ¬Arc6 d x x c' := by
  intro edge
  cases edge

theorem hasCycle (h : Nat) (hl : 4 ≤ h) :
    Circuit (Arc6 (family h hl)) (j a) h := by
  obtain ⟨xs,out,run,ne,nd⟩ := Multi.round_trip (v := j a)
    (noLoop _) (strong (family h hl)) ⟨j b,by simp⟩
  have cyc : Circuit (Arc6 (family h hl)) (j a) xs.length :=
    ⟨xs,out,run,nd,rfl,List.length_pos_iff.mpr ne⟩
  have eq := uniform h hl _ cyc
  rw [eq] at cyc
  exact cyc

theorem result (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    Palette (Arc6 d) 3 ∧ Strong (Arc6 d) ∧ Good (Arc6 d) PC ∧
    (∀ x n, Circuit (Arc6 d) x n → n = h) ∧ Circuit (Arc6 d) (j a) h ∧
    (h % 2 = 0 → Bipartite (Arc6 d)) ∧
    Blocks.All (fun x y => x ≠ y ∧ Walk d x y) (fun x => x = j c) ∧
    ¬ ∃ K, Kernel (Arc6 d) PC K :=
  ⟨fun _ _ _ e => Nat.lt_succ_of_le (palette e), strong _,proper h hl,
    fun x _ => uniform h hl x,hasCycle h hl,evenBipartite h hl,separation _⟩
end Stretch.Six
