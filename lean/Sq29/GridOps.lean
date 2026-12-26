import Sq29.Integer

namespace Sq29.Discrete

def rot (k : Nat) (p : Z2) : Z2 :=
  match k % 4 with
  | 0 => p
  | 1 => turn p
  | 2 => (-p.1,-p.2)
  | _ => (-(turn p).1,-(turn p).2)

def Ray.rotate (v : Ray) (k : Nat) : Ray := ⟨rot k v.d,v.len⟩

/-- Unique representative for each signed ray. The wrap endpoint is
represented using the first ray of the next quadrant. -/
def Grid.ray (g : Grid) (j : Nat) : Ray :=
  (g.base (j % g.K)).rotate (j / g.K)

def axialWidth (v w : Ray) : Int :=
  2000000 * (max (ip v.d w.d) (-(ip v.d w.d)) + max (det v.d w.d) (-(det v.d w.d))) / v.len

def Grid.width (g : Grid) (a j : Nat) : Int :=
  let n := g.ray j
  if g.incident a j then
    let dt := g.edge (a+1) - g.edge a
    2000000 * n.len * (2*g.q*g.q - dt*dt) / (2*g.q*g.q)
  else
    min (axialWidth (g.base a) n) (axialWidth (g.base (a+1)) n)

def Grid.ends (g : Grid) (a k : Nat) : List Ray :=
  [g.ray (a+k*g.K),g.ray ((a+1+k*g.K) % (4*g.K))]

def Grid.own (g : Grid) (m : Z2) (a k : Nat) : Rule :=
  (g.ends a k).map fun n => ⟨n.d, ip n.d m - 1946000*n.len⟩

def Grid.ban (g : Grid) (p : Z2) (a : Nat) : Rule :=
  (List.range 4).flatMap fun k =>
    [a+k*g.K,(a+1+k*g.K) % (4*g.K)].map fun j =>
      let d := (g.ray j).d
      ⟨d, ip d p + g.width a j⟩

def Grid.useNearest (g : Grid) (m p : Z2) (a k : Nat) : Bool :=
  (g.ends a k).all fun n => decide (0 < ip n.d (m.1-p.1,m.2-p.2))

def Grid.nearest (g : Grid) (m p : Z2) (a k : Nat) : Rule :=
  (g.ends a k).flatMap fun n =>
    [1,2,3].map fun b =>
      let w := rot b n.d
      ⟨(n.d.1-w.1,n.d.2-w.2), ip n.d m - ip w p⟩

end Sq29.Discrete
