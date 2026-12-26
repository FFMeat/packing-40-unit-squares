import Symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace Gobel
open Sq29

abbrev I := Fin 4
abbrev K := Fin 6
abbrev Idx := (I × K) ⊕ (I × I)
abbrev corner (r : I) (k : K) : Idx := .inl (r,k)
abbrev mid (i j : I) : Idx := .inr (i,j)
abbrev Plan := Idx → Tile

theorem count : Fintype.card Idx = 40 := by
  simp [Idx,K,I,Fintype.card_sum,Fintype.card_prod]

def h (i : I) : ℝ := (i.val:ℝ) - 3/2
def step (k : K) : V :=
  match k.val with
  | 0 => loc (1/2) (1/2)
  | 1 => loc (3/2) (1/2)
  | 2 => loc (5/2) (1/2)
  | 3 => loc (1/2) (3/2)
  | 4 => loc (3/2) (3/2)
  | _ => loc (1/2) (5/2)

def quarter (r : I) (x : V) : V :=
  match r.val with
  | 0 => x
  | 1 => J x
  | 2 => -x
  | _ => -J x

def ref : Plan
  | .inl (r,k) => ⟨quarter r (step k), ex⟩
  | .inr (i,j) => ⟨pt (h i) (h j), diag⟩

def spin : Idx → Idx
  | .inl (r,k) => corner (r+1) k
  | .inr (i,j) => mid (3-j) i

def rotate (P : Plan) (i : Idx) := cwT (P (spin i))

theorem spin_four (i : Idx) : spin (spin (spin (spin i))) = i := by
  revert i
  decide

theorem spin_inj : Function.Injective spin := by
  intro i j e
  have k := congrArg (fun v => spin (spin (spin v))) e
  simpa only [spin_four] using k

theorem step_quarter (r : I) (z : V) : cw (quarter (r+1) z) = quarter r z := by
  fin_cases r
  · change cw (J z) = z
    simp [cw,J]
  · change cw (-z) = J z
    simp [cw,J]
  · change cw (-J z) = -z
    ext <;> simp [cw,J]
  · change cw z = -J z
    ext <;> simp [cw,J]

theorem h_inv (i : I) : h (3-i) = -h i := by
  fin_cases i <;> norm_num [h,Fin.sub_def]

theorem spin_ref (i : Idx) : rotate ref i = ref i := by
  rcases i with ⟨r,k⟩|⟨i,j⟩
  · change (⟨cw (quarter (r+1) (step k)),ex⟩ : Tile) = ⟨quarter r (step k),ex⟩
    rw [step_quarter]
  · change (⟨cw (pt (h (3-j)) (h i)),diag⟩ : Tile) = ⟨pt (h i) (h j),diag⟩
    rw [cw_pt,h_inv,neg_neg]

theorem scene (i : Idx) : (ref i).unit := by
  rcases i with ⟨r,k⟩|⟨i,j⟩
  · change dot ex ex = 1
    simp [ex,dot]
  · exact dsq

def Nearby (P : Plan) :=
  ∀ i, Close (P i).z (ref i).z ∧ Close (P i).u (ref i).u

structure Good (P : Plan) : Prop where
  pack : Packing answer P
  near : Nearby P

variable {P : Plan} {L : ℝ}
theorem weaker (p : Packing L P) (l : L ≤ answer) (n : Nearby P) : Good P := by
  refine ⟨⟨fun i => ⟨(p.1 i).1,fun x g => ?_⟩,p.2⟩,n⟩
  have a := (p.1 i).2 x g
  constructor <;> linarith only [l,a.1,a.2]

theorem Good.rotate (a : Good P) : Good (Gobel.rotate P) := by
  refine ⟨⟨fun i => ⟨(a.pack.1 (spin i)).1,cw_fits (a.pack.1 (spin i)).2⟩,?_⟩,?_⟩
  · exact fun i j g => cw_apart (a.pack.2 _ _ (spin_inj.ne g))
  intro i
  rw [← spin_ref i]
  exact ⟨close_cw (a.near (spin i)).1,(a.near (spin i)).2⟩

theorem Good.at_ref (a : Good P) (i : Idx) : Near (P i) (ref i).z (ref i).u :=
  ⟨(a.pack.1 i).1,(a.near i).1,(a.near i).2⟩

theorem Good.flipped (a : Good P) : Arm answer
    (swT (P (corner 0 0))) (swT (P (corner 0 3))) (swT (P (corner 0 5))) :=
  near_arm (sw_near (a.at_ref (corner 0 0))) (sw_near (a.at_ref (corner 0 3)))
    (sw_near (a.at_ref (corner 0 5))) (sw_fits (a.pack.1 _).2) (sw_fits (a.pack.1 _).2)
    (sw_apart (a.pack.2 _ _ (by decide))) (sw_apart (a.pack.2 _ _ (by decide)))

end Gobel
