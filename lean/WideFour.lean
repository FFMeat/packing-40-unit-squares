import WideStops

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

def Loose (T : Tile) (t : ℝ) := T.unit ∧ Box T.z (site t) (1/20)

theorem site_offset (x y : ℝ) : site y - site x = (y-x) • diag := by
  ext <;> simp [site,pt] <;> ring

theorem on_row (h : Loose A x) (g : Loose B y) (r : y-x=1 ∨ y-x= -1) (n : Apart A B) :
    ∃ v, Axis A.u v ∧ RowCell (⟨A.z,v⟩ : Tile) x := by
  have p : Axis diag (site y - site x) := by
    rw [site_offset]
    rcases r with u|u
    · rw [u,one_smul];exact Or.inl rfl
    · rw [u,neg_smul,one_smul];exact Or.inr (.inl rfl)
  obtain ⟨v,e,t⟩ := near_slope h.1 g.1 n h.2 g.2 p
  exact ⟨v,e,e.norm h.1,h.2,t⟩

theorem four (w : Loose W (1/2)) (x : Loose X (3/2)) (y : Loose Y (5/2))
    (z : Loose Z (7/2)) (l : Apart W X) (m : Apart X Y) (r : Apart Y Z)
    (p : Paid u) (q : Paid v) (a : ¬W.inner u) (b : ¬Z.inner (rev v)) : False := by
  obtain ⟨w',ew,sw⟩ := on_row w x (by left;norm_num) l
  obtain ⟨x',ex',sx⟩ := on_row x y (by left;norm_num) m
  obtain ⟨y',ey',sy⟩ := on_row y z (by left;norm_num) r
  obtain ⟨z',ez,sz⟩ := on_row z y (by right;norm_num) (fun p i j => r p j i)
  have k : Bridge (ray answer) ⟨W.z,w'⟩ ⟨X.z,x'⟩ ⟨Y.z,y'⟩ ⟨Z.z,z'⟩ :=
    ⟨sw.cross,sx.cross,sy.cross,sz.cross,
      fun t i j => l t ((same_open w.1 ew t).mp i) ((same_open x.1 ex' t).mp j),
      fun t i j => m t ((same_open x.1 ex' t).mp i) ((same_open y.1 ey' t).mp j),
      fun t i j => r t ((same_open y.1 ey' t).mp i) ((same_open z.1 ez t).mp j)⟩
  have fw := west_stop sw p (fun t => a ((same_open w.1 ew _).mp t))
  have fz := east_stop sz q (fun t => b ((same_open z.1 ez _).mp t))
  linarith only [fw,fz,k.length]

end Wide

end Gobel
