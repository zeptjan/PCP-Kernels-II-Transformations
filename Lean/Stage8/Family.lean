import Bounds
import Links
namespace Stretch.Six
open Obstruction V J E Label
variable {d : Plan}
def occupies (K : V d → Prop) (i : Label) := ∃ x, tag x = i ∧ K x

-- For this candidate, retain cross-block witnesses unless both blocks
-- are selected. Required positive entries survive by independence.
def rel (K : V d → Prop) (i l : Label) :=
  i ≠ l ∧ (∃ x y : V d, tag x = i ∧ tag y = l ∧ Reach (Arc6 d) PC x y) ∧
    ¬(occupies K i ∧ occupies K l)

theorem onto (d : Plan) (i : Label) : ∃ x : V d, tag x = i := by
    cases i
    · exact ⟨j a,rfl⟩
    · exact ⟨j b,rfl⟩
    · exact ⟨j c,rfl⟩
    · exact ⟨m p 0 (Nat.zero_le _),rfl⟩
    · exact ⟨m q 0 (Nat.zero_le _),rfl⟩
    · exact ⟨m r 0 (Nat.zero_le _),rfl⟩
    · exact ⟨m t 0 (Nat.zero_le _),rfl⟩
    · exact ⟨m u 0 (Nat.zero_le _),rfl⟩
    · exact ⟨m w 0 (Nat.zero_le _),rfl⟩

theorem projected {K : V d → Prop} (k : Kernel (Arc6 d) PC K) :
    Blocks.All (rel K) (occupies K) := by
  refine ⟨fun _ _ => trivial,fun _ _ a' b' r' => r'.2.2 ⟨a',b'⟩,?_⟩
  intro i _ missing
  obtain ⟨x,rfl⟩ := onto d i
  obtain ⟨y,ky,xy⟩ := k.absorbs x (fun hx => missing ⟨x,rfl,hx⟩)
  exact ⟨tag y,⟨y,rfl,ky⟩,fun e => missing ⟨y,e.symm,ky⟩,⟨x,y,rfl,rfl,xy⟩,fun z => missing z.1⟩

theorem upper {K : V d → Prop} (e : E) {l} (h : rel K (el e) l) :
    el e ≠ l ∧ bounds e l := by
  refine ⟨h.1,?_⟩
  obtain ⟨x,y,hx,rfl,xy⟩ := h.2.1
  cases x with
  | j s => cases s <;> cases e <;> contradiction
  | m f i hi =>
    have eq : f = e := by cases f <;> cases e <;> first | rfl | contradiction
    subst f
    exact bound xy

def covers (d : Plan) (i l : Label) := ∀ x y : V d, tag x = i → tag y = l → Reach (Arc6 d) PC x y

theorem lower {K : V d → Prop} (k : Kernel (Arc6 d) PC K) (i l : Label)
    (ne : i ≠ l) (xy : covers d i l) : rel K i l := by
  obtain ⟨x,hx⟩ := onto d i
  obtain ⟨y,hy⟩ := onto d l
  refine ⟨ne,⟨x,y,hx,hy,xy x y hx hy⟩,?_⟩
  rintro ⟨⟨x',a',kx⟩,⟨y',b',ky⟩⟩
  exact k.independent x' y' kx ky (xy x' y' a' b')

theorem tagJ (x : V d) (s : J) (h : tag x = jl s) : x = j s := by
  cases x with
  | j v => cases v <;> cases s <;> first | rfl | contradiction
  | m e _ _ => cases e <;> cases s <;> contradiction

theorem tagM (x : V d) (e : E) (h : tag x = el e) : ∃ i hi, x = m e i hi := by
  cases x with
  | j v => cases v <;> cases e <;> contradiction
  | m g i hi =>
    have eq : g = e := by cases g <;> cases e <;> first | rfl | contradiction
    subst g
    exact ⟨i,hi,rfl⟩

theorem pattern {K : V d → Prop} (k : Kernel (Arc6 d) PC K) : Pattern (rel K) := by
  constructor
  · intro l h
    obtain ⟨ne,s⟩ := upper r h
    exact Or.resolve_left s (Ne.symm ne)
  · intro l h
    obtain ⟨ne,s⟩ := upper p h
    exact Or.resolve_left s (Ne.symm ne)
  · intro l h
    obtain ⟨ne,s⟩ := upper q h
    exact Or.resolve_left s (Ne.symm ne)
  · intro l h
    obtain ⟨ne,s⟩ := upper u h
    exact Or.resolve_left s (Ne.symm ne)
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x c hx
    obtain rfl := tagJ y a hy
    exact ((cb (d := d)).add (ba (d := d)) (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x c hx
    obtain rfl := tagJ y b hy
    exact (cb (d := d)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x c hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y p hy
    obtain ⟨_,endLeg⟩ := headLeg p iy hy_proof
    exact (((cb (d := d)).add (ba (d := d)) (by decide) (by simp only [tag]; decide)).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain ⟨ix,hx_proof,rfl⟩ := tagM x q hx
    obtain rfl := tagJ y c hy
    exact ((suffixLeg q ix hx_proof).add (fullLeg d u (by decide)) (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x c hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y t hy
    obtain ⟨_,endLeg⟩ := headLeg t iy hy_proof
    exact (((cb (d := d)).add (ba (d := d)) (by decide) (by simp only [tag]; decide)).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x a hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y r hy
    obtain ⟨_,endLeg⟩ := headLeg r iy hy_proof
    exact ((fullLeg d w (by decide)).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x b hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y r hy
    obtain ⟨_,endLeg⟩ := headLeg r iy hy_proof
    exact (((ba (d := d)).add (fullLeg d w (by decide)) (by decide) (by simp only [tag]; decide)).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain rfl := tagJ x c hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y r hy
    obtain ⟨_,endLeg⟩ := headLeg r iy hy_proof
    exact endLeg.path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain ⟨ix,hx_proof,rfl⟩ := tagM x t hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y r hy
    obtain ⟨_,endLeg⟩ := headLeg r iy hy_proof
    exact ((((suffixLeg t ix hx_proof).add (ba (d := d)) (by decide) (by simp only [tag]; decide)).add (fullLeg d w (by decide)) (by decide) (by simp only [tag]; decide)).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain ⟨ix,hx_proof,rfl⟩ := tagM x w hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y r hy
    obtain ⟨_,endLeg⟩ := headLeg r iy hy_proof
    exact ((suffixLeg w ix hx_proof).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain ⟨ix,hx_proof,rfl⟩ := tagM x p hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y q hy
    obtain ⟨_,endLeg⟩ := headLeg q iy hy_proof
    exact (((suffixLeg p ix hx_proof).add (fullLeg d t (by decide)) (by decide) (by simp only [tag]; decide)).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain ⟨ix,hx_proof,rfl⟩ := tagM x q hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y u hy
    obtain ⟨_,endLeg⟩ := headLeg u iy hy_proof
    exact ((suffixLeg q ix hx_proof).add endLeg (by decide) (by simp only [tag]; decide)).path
  · apply lower k _ _ (by decide)
    intro x y hx hy
    obtain ⟨ix,hx_proof,rfl⟩ := tagM x u hx
    obtain ⟨iy,hy_proof,rfl⟩ := tagM y p hy
    obtain ⟨_,endLeg⟩ := headLeg p iy hy_proof
    exact ((((suffixLeg u ix hx_proof).add (cb (d := d)) (by decide) (by simp only [tag]; decide)).add (ba (d := d)) (by decide) (by simp only [tag]; decide)).add endLeg (by decide) (by simp only [tag]; decide)).path

theorem noKernel (d : Plan) : ¬ ∃ K, Kernel (Arc6 d) PC K := by
  rintro ⟨K,k⟩
  exact impossible (pattern k) (projected k)

theorem allLengths (h : Nat) (hl : 4 ≤ h) :
    ¬ ∃ K, Kernel (Arc6 (family h hl)) PC K := noKernel _
end Stretch.Six
