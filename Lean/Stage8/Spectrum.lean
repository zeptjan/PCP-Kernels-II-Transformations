import Alternating
/- Counting after arbitrary vertex deletions. A six-bit row describes one
block. The only compiled decision is the final, local table check. -/
namespace Spectrum
open Repair Family
abbrev R := Fin 64
def bit (r : R) (t : T) := r.val.testBit t.val
def ts := List.finRange 6
def rows := List.finRange 64
def pack6 (a b c d e f : Bool) := Fin.ofNat 64
  (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat)
def encode (p : T → Bool) := pack6 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
theorem read (p : T → Bool) (t : T) : bit (encode p) t = p t := by
  have h : ∀ a b c d e f : Bool, ∀ i : T, bit (pack6 a b c d e f) i =
      [a,b,c,d,e,f][i.val]'(by change i.val < 6; exact i.isLt) := by decide +kernel
  unfold encode
  rw [h]
  have l : ∀ i : T, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases l t with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem bit_inj (r s : R) (h : ∀ t, bit r t = bit s t) : r = s := by
  have rt : ∀ a : R, encode (bit a) = a := by decide +kernel
  exact (rt r).symm.trans ((congrArg encode (funext h)).trans (rt s))
structure D where
  u : R
  c : R
def canonical (d : D) : Bool := ts.all fun t =>
  !(bit d.c t) || (t.val % 2 == 1 && bit d.u t && bit d.u (t+3))
def dataRows : List D := rows.flatMap fun u =>
  (rows.map fun c => D.mk u c).filter canonical

-- A crossing and a chord can only be terminal. Dropping each rotation's
-- source keeps the search simple, even when a chord points backwards.
def go (c x y : R) : Nat → (T → Bool) → T → Bool
 | 0, _, _ => false
 | n+1, u, t => u t && ((u (t+1) && bit x (t+1)) || bit y (t+3) ||
     (bit c t && u (t+3) && bit x (t+3)) ||
     go c x y n (fun j => u j && j != t) (t+1))
def fits (d : D) (x y : R) : Bool :=
  ts.all fun t => bit x t == (bit d.u t && !(go d.c x y 6 (bit d.u) t))

-- Compile each local transition table once, retaining the indices of
-- rows with a nonempty set of possible successor slices.
structure Table where
  d : D
  a : Array (Array Bool)
  src : List R
def mk (d : D) : Table :=
  let a := Array.ofFn (n:=64) fun x => Array.ofFn (n:=64) fun y => fits d x y
  ⟨d,a,rows.filter fun x => a[x.val]!.any id⟩
def ok (a : Table) (x y : R) : Bool := a.a[x.val]![y.val]!
abbrev Triple := R × R × R
def solutions (a b c : Table) : List Triple :=
  a.src.flatMap fun x => b.src.flatMap fun y =>
    if ok a x y then (c.src.filter fun z => ok b y z && ok c z x).map fun z => (x,y,z)
    else []

def extremal (a b c : D) : Bool :=
  b.u == 63 && c.u == 0 && ts.any fun t =>
    bit a.c t && (ts.all fun j =>
      bit a.u j == (j == t || j == t+5 || j == t+4 || j == t+3 ||
        (j == t+2 && bit a.u (t+2))))
def pattern (a b c : D) :=
  extremal a b c || extremal b c a || extremal c a b
def test (a b c : Table) : Bool :=
  let l := solutions a b c
  decide l.Nodup && l.length <= 8 && ((l.length == 8) == pattern a.d b.d c.d)
def check : Bool :=
  let tables := dataRows.map mk
  tables.all fun a => tables.all fun b => tables.all fun c => test a b c
theorem computation : check = true := by native_decide
#print axioms computation
end Spectrum
