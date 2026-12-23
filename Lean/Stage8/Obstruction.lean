import Applications

/- Only the indicated entries of the nine-block table matter. The graph-to-table
   reduction for the six-chain family is proved in Family.md. -/
namespace Stretch.Obstruction
open Blocks
inductive Label where
  | A | B | C | P | Q | R | T | U | W
open Label
structure Pattern (E : Rel Label) : Prop where
  r : ∀ y, E R y → y = C
  p : ∀ y, E P y → y = A ∨ y = B ∨ y = Q ∨ y = T
  q : ∀ y, E Q y → y = B ∨ y = C ∨ y = U
  u : ∀ y, E U y → y = A ∨ y = B ∨ y = C ∨ y = P ∨ y = T ∨ y = W
  ca : E C A
  cb : E C B
  cp : E C P
  qc : E Q C
  ct : E C T
  ar : E A R
  br : E B R
  cr : E C R
  tr : E T R
  wr : E W R
  pq : E P Q
  qu : E Q U
  up : E U P

theorem impossible {E : Rel Label} (p : Pattern E) {K} (k : All E K) : False := by
  have nc : ¬K C := by
    intro c
    obtain ⟨y,b,r⟩ := k.abs P trivial (fun a => k.indep C P c a p.cp)
    rcases p.p _ r with rfl|rfl|rfl|rfl
    · exact k.indep C A c b p.ca
    · exact k.indep C B c b p.cb
    · exact k.indep Q C b c p.qc
    · exact k.indep C T c b p.ct
  have kr : K R := by
    apply Classical.byContradiction
    intro n
    obtain ⟨y,b,r⟩ := k.abs R trivial n
    exact nc (p.r y r ▸ b)
  have na : ¬K A := fun a => k.indep A R a kr p.ar
  have nb : ¬K B := fun a => k.indep B R a kr p.br
  have nt : ¬K T := fun a => k.indep T R a kr p.tr
  have nw : ¬K W := fun a => k.indep W R a kr p.wr
  have pq : ¬K P → K Q := by
    intro n
    obtain ⟨y,b,r⟩ := k.abs P trivial n
    rcases p.p _ r with rfl|rfl|rfl|rfl
    all_goals first | exact b | contradiction
  have qu : ¬K Q → K U := by
    intro n
    obtain ⟨y,b,r⟩ := k.abs Q trivial n
    rcases p.q _ r with rfl|rfl|rfl
    all_goals first | exact b | contradiction
  have up : ¬K U → K P := by
    intro n
    obtain ⟨y,b,r⟩ := k.abs U trivial n
    rcases p.u _ r with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact b | contradiction
  have np : ¬K P := fun a => k.indep U P (qu (fun b => k.indep P Q a b p.pq)) a p.up
  exact np (up (fun a => k.indep Q U (pq np) a p.qu))

theorem no_kernel {V : Type} {G : Graph V} {f : V → Label} {E : Rel Label}
    (onto : ∀ i, ∃ x, f x = i) (irr : ∀ i, ¬E i i) (p : Pattern E)
    (cross : ∀ x y, f x ≠ f y → (Reach G PC x y ↔ E (f x) (f y))) :
    ¬ ∃ K, Kernel G PC K := by
  rintro ⟨K,k⟩
  exact impossible p (((complete_cross onto irr cross) (fun _ => True) K).mp
    ((interpretation G PC K).mpr k)).1
end Stretch.Obstruction
