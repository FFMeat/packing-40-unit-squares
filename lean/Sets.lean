/-! Finite test: every set of five unused marks avoids one of the groups, or it is in the list of known classes.
Computation only, no Mathlib. The mirror images are read from lists, as in `StartT.lean` of case 29, where vectors
were too slow. -/
namespace Sq29.Forty

/-- the image of each mark under the reflection of the first axis, and under the half turn -/
def mirList : List Nat := [5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8, 7, 6, 18, 17, 16, 15, 14, 13, 25, 24, 23, 22, 21, 20, 19, 31, 30, 29, 28, 27, 26, 38, 37, 36, 35, 34, 33, 32, 44, 43, 42, 41, 40, 39]
def rotList : List Nat := [44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

def turn (l : List (Nat × Nat)) (m : Nat) : Nat := l.foldl (fun s p => if m.testBit p.1 then s ||| 2^p.2 else s) 0

/-- `k` has a mark exactly if `h` has its image -/
def isImage (l : List (Nat × Nat)) (h k : Nat) : Bool := l.all fun p => k.testBit p.1 == h.testBit p.2

/-- the image of a group, checked, so that nothing about `turn` has to be proved -/
def image (l : List (Nat × Nat)) (m : Nat) : Nat := let k := turn l m; if isImage l m k then k else m

def mirPairs : List (Nat × Nat) := (List.range 45).zip mirList
def rotPairs : List (Nat × Nat) := (List.range 45).zip rotList

def images (m : Nat) : List Nat := let r := image rotPairs m; [m, r, image mirPairs m, image mirPairs r]

/-- Every set of `k` marks below `n` avoids a group of the list, or together with `u` it is a known class. -/
def avoid (H : List Nat) : Nat → Nat → List Nat → Nat → Bool
  | 0, _, G, u => !G.isEmpty || H.contains u
  | 1, n, G, u => (List.range n).all fun a => (G.any fun S => !S.testBit a) || H.contains (u ||| 2^a)
  | k+2, n, G, u => (List.range n).all fun a => avoid H (k+1) a (G.filter fun S => !S.testBit a) (u ||| 2^a)

/-- the known packing: unused marks 15 or 16, 19, 22, 25, 28 or 29 -/
def known : List Nat := [15,16].flatMap fun a => [28,29].map fun b => 2^a ||| 2^19 ||| 2^22 ||| 2^25 ||| 2^b

def full : Nat := 2^45-1

end Sq29.Forty
