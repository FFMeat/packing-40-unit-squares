import Closure

noncomputable section
namespace Gobel
open Sq29

variable {A : Tile} {P : Plan} {L : ℝ}

theorem row_second (a : Near A (loc (3/2) (1/2)) ex) (b : A.fits answer)
    (e : A.u=ex) (f : A.z.1=3/2-answer/2) (g : Apart A (ref (corner 0 4))) :
    A.z = loc (3/2) (1/2) := by
  refine Prod.ext f ?_
  change A.z.2 = 1/2-answer/2
  refine le_antisymm ?_ (inside_floor b e)
  by_contra! k
  let p : V := (A.z.1,(A.z.2+(3/2-answer/2))/2)
  have z := a.pos.2
  simp [loc,abs_le] at z
  have i : A.inner p := by
    apply (inner_proj a.valid p).mpr
    rw [e]
    simp [p,ex,dot,J,abs_lt]
    constructor <;> linarith only [k,z.2]
  apply g p i
  apply (inner_proj (scene _) p).mpr
  change |dot ex (p-loc (3/2) (3/2))|<1/2 ∧ |dot (J ex) (p-loc (3/2) (3/2))|<1/2
  simp [p,loc,ex,dot,J,f,abs_lt]
  constructor <;> linarith only [k,z.2]

theorem Good.corner_zero (p : Good P) (k : K) : P (corner 0 k)=ref (corner 0 k) := by
  have b := p.bottom
  have a := p.upright
  have v := p.sixth
  have u : swT (ref (corner 0 4)) = ref (corner 0 4) := by
    change swT (⟨loc (3/2) (3/2),ex⟩:Tile) = _
    simp only [swT,loc,ex,sw,neg_zero]
    rfl
  fin_cases k
  · exact tiles (Prod.ext b.ax a.ax) b.au
  · have g := p.pack.2 (corner 0 1) (corner 0 4) (by decide)
    rw [v] at g
    exact tiles (row_second (p.at_ref (corner 0 1)) (p.pack.1 _).2 b.bu b.bx g) b.bu
  · exact tiles b.cz b.cu
  · have g := sw_apart (p.pack.2 (corner 0 3) (corner 0 4) (by decide))
    rw [v,u] at g
    have t := row_second (sw_near (p.at_ref (corner 0 3))) (sw_fits (p.pack.1 _).2) a.bu a.bx g
    have q : swT (P (corner 0 3))=⟨loc (3/2) (1/2),ex⟩ := tiles t a.bu
    have m := congrArg swT q
    rw [sw_sw] at m
    simp only [swT,loc,ex,sw,neg_zero] at m
    exact m
  · exact v
  · have q : swT (P (corner 0 5))=⟨loc (5/2) (1/2),ex⟩ := tiles a.cz a.cu
    have m := congrArg swT q
    rw [sw_sw] at m
    simp only [swT,loc,ex,sw,neg_zero] at m
    exact m

theorem undo {i : Idx} (e : rotate P i = ref i) : P (spin i) = ref (spin i) := by
  rw [← spin_ref i] at e
  have j := congrArg (fun A => cwT (cwT (cwT A))) e
  change cwT (cwT (cwT (cwT (P (spin i))))) = cwT (cwT (cwT (cwT (ref (spin i))))) at j
  rwa [cw_four,cw_four] at j

theorem Good.side (p : Good P) (r : I) (k : K) :
    P (corner r k)=ref (corner r k) := by
  fin_cases r
  · exact p.corner_zero k
  · exact undo (p.rotate.corner_zero k)
  · exact undo (undo (p.rotate.rotate.corner_zero k))
  · exact undo (undo (undo (p.rotate.rotate.rotate.corner_zero k)))

theorem local_rigid (g : Packing L P) (n : Nearby P) (s : L≤answer) :
    L=answer ∧ P=ref := by
  have a := weaker g s n
  refine ⟨le_antisymm s (local_bound g n),?_⟩
  funext i
  rcases i with ⟨r,k⟩|⟨j,k⟩
  · exact a.side r k
  · exact a.central j k

end Gobel
