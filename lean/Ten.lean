import Gate

noncomputable section
namespace Gobel
open Sq29

variable {A B C D E F W X Y Z : Tile} {L : ℝ} {l : Line}

structure Bridge (l : Line) (W X Y Z : Tile) : Prop where
  w : Cross l W (1/2)
  x : Cross l X (3/2)
  y : Cross l Y (5/2)
  z : Cross l Z (7/2)
  wx : Apart W X
  xy : Apart X Y
  yz : Apart Y Z

theorem run_ge (L : ℝ) : 4 ≤ run L ↔ answer ≤ L := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have p := Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)
  unfold run answer
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ p
    linarith only [h,s]
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h p.le,s]

theorem run_answer : run answer = 4 := by
  unfold run answer
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem Bridge.length (h : Bridge l W X Y Z) : west l W + 4 ≤ east l Z := by
  linarith only [h.w.cost,h.x.cost,h.y.cost,h.z.cost,
    h.w.ordered h.x h.wx (by norm_num),h.x.ordered h.y h.xy (by norm_num),
    h.y.ordered h.z h.yz (by norm_num)]

def On (l : Line) (T : Tile) (x : ℝ) := T.u=l.d ∧ dot l.d (T.z-l.o) = x
def Pinned (l : Line) (W X Y Z : Tile) :=
  On l W (1/2) ∧ On l X (3/2) ∧ On l Y (5/2) ∧ On l Z (7/2)

theorem Bridge.lock (h : Bridge l W X Y Z) (a : 0 ≤ west l W) (b : east l Z ≤ 4) :
    Pinned l W X Y Z := by
  have j := h.w.ordered h.x h.wx (by norm_num)
  have m := h.x.ordered h.y h.xy (by norm_num)
  have n := h.y.ordered h.z h.yz (by norm_num)
  have r : west l W = 0 ∧ west l X = 1 ∧ west l Y = 2 ∧ west l Z = 3 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,h.w.cost,h.x.cost,h.y.cost,h.z.cost,j,m,n]
  obtain ⟨u,s⟩ := h.w.fixed (by linarith only [j,r.1,r.2.1])
  obtain ⟨v,t⟩ := h.x.fixed (by linarith only [m,r.2.1,r.2.2.1])
  obtain ⟨w,g⟩ := h.y.fixed (by linarith only [n,r.2.2.1,r.2.2.2])
  obtain ⟨i,k⟩ := h.z.fixed (by linarith only [b,r.2.2.2])
  exact ⟨⟨u,by linarith only [s,r.1]⟩,⟨v,by linarith only [t,r.2.1]⟩,
    ⟨w,by linarith only [g,r.2.2.1]⟩,⟨i,by linarith only [k,r.2.2.2]⟩⟩

structure ArmLock (L : ℝ) (A B C : Tile) : Prop where
  au : A.u=ex
  bu : B.u=ex
  cu : C.u=ex
  ax : A.z.1=1/2-L/2
  bx : B.z.1=3/2-L/2
  cz : C.z=(5/2-L/2,1/2-L/2)

theorem ArmLock.from_arm (h : Arm L A B C) (e : toe C = elbow L ∧ C.u = ex) :
    ArmLock L A B C := by
  obtain ⟨a,b,i,j,k⟩ := h.straight e.1 e.2
  exact ⟨a,b,e.2,i,j,k⟩

/-- The three tiles at the far end are supplied in reflected coordinates. -/
structure Ten (L : ℝ) (A B C W X Y Z D E F : Tile) : Prop where
  first : Arm L A B C
  last : Arm L D E F
  row : Bridge (ray L) W X Y Z
  seen : LooksLeft W C
  back : LooksRight Z F
  wc : Apart W C
  zf : Apart Z (flipTile F)

theorem Ten.minimum (h : Ten L A B C W X Y Z D E F) : answer ≤ L := by
  have a := (stops_left h.first h.row.w h.seen h.wc).1
  have b := (stops_right h.last h.row.z h.back h.zf).1
  exact (run_ge L).mp (by linarith only [a,b,h.row.length])

theorem Ten.equality (h : Ten L A B C W X Y Z D E F) (m : L ≤ answer) :
    L = answer ∧ ArmLock L A B C ∧ ArmLock L D E F ∧ Pinned (ray L) W X Y Z := by
  have e := le_antisymm m h.minimum
  have k : run L = 4 := e ▸ run_answer
  obtain ⟨a,p⟩ := stops_left h.first h.row.w h.seen h.wc
  obtain ⟨b,q⟩ := stops_right h.last h.row.z h.back h.zf
  exact ⟨e,ArmLock.from_arm h.first (p (by linarith only [a,b,k,h.row.length])),
    ArmLock.from_arm h.last (q (by linarith only [a,b,k,h.row.length])),
    h.row.lock a (b.trans k.le)⟩

end Gobel
