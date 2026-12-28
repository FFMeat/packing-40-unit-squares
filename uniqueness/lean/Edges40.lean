import Metric40

/-! The thirty-two boundary windows. A free tile misses the closed strips
they cover, even if the actual tiles touch on the seams of the strips. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {F : Board} {i : Idx} {z : V} {k : Fin 40}

theorem arm (s : Supply) (p : Packing answer F) :
    ∃ a b c, Window (F a).z (corner 0 0) ∧ Window (F b).z (corner 0 1) ∧
    Window (F c).z (corner 0 2) ∧ Wall (F a) (F b) (F c) := by
  obtain ⟨f,h⟩ := assign p (s F p)
  exact ⟨f (corner 0 0),f (corner 0 1),f (corner 0 2),h.pos _ (by decide),
    h.pos _ (by decide),h.pos _ (by decide),(ten h).1⟩

theorem row_slot (i : I) : mid i 0 ∈ slots := by fin_cases i <;> decide

theorem row (s : Supply) (p : Packing answer F) (i : I) :
    ∃ j, Window (F j).z (mid i 0) ∧ Axis (F j).u diag ∧
      uu (F j).z = h i ∧ |vv (F j).z+3/2| ≤ 71/1000 := by
  obtain ⟨f,e⟩ := assign p (s F p)
  obtain ⟨a,b⟩ := (ten e).2.2 i
  have c := e.pos _ (row_slot i)
  refine ⟨f (mid i 0),c,a,b,?_⟩
  have w := axis_deviation (d:=J diag) c (by rw [dot_JJ,dsq])
  change |vv (F (f (mid i 0))).z - vv (pt (h i) (h 0))| ≤ _ at w
  rwa [vv_pt,gh0,sub_neg_eq_add] at w

theorem miss (p : Packing answer F) (f : Free (F k).z) {j : Fin 40}
    (w : Window (F j).z i) (b : border i) (a : (F j).closed z) : ¬(F k).inner z := by
  apply Rival29.outside (p.1 k).1 (p.1 j).1 _ a
  apply p.2
  rintro rfl
  exact f _ b w

theorem wall_avoid (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (m : 0 ≤ xy z) (n : xy z ≤ 3) (u : 1/20 ≤ yy z) (v : yy z ≤ 1) :
    ¬(F k).inner z := by
  obtain ⟨a,b,c,ha,hb,hc,w⟩ := arm s p
  have piece {j : Fin 40} {l : K} {x : ℝ}
      (t : Window (F j).z (corner 0 l)) (e : border (corner 0 l))
      (r : (ref (corner 0 l)).z = loc x (1/2)) (d : Axis (F j).u ex)
      (h : (F j).z.1 = x-answer/2) (lo : x-1/2 ≤ xy z) (hi : xy z ≤ x+1/2) :
      ¬(F k).inner z := by
    apply miss p f t e
    apply closed_upright (p.1 j).1 d
    · rw [show xy (F j).z = x by simp [xy,h],abs_le]
      constructor <;> linarith only [lo,hi]
    · have l := (depths (p.1 j).1 (p.1 j).2).2.2.1
      have y := (abs_le.mp t.2).2
      rw [r] at y
      change (F j).z.2 - (1/2-answer/2) ≤ _ at y
      rw [abs_le]
      unfold yy at *
      constructor <;> linarith only [y,l,u,v]
  by_cases r : xy z ≤ 1
  · exact piece (x:=1/2) ha (by decide) rfl w.a w.ax (by linarith) (by linarith)
  by_cases t : xy z ≤ 2
  · exact piece (x:=3/2) hb (by decide) rfl w.b w.bx (by linarith) (by linarith)
  exact piece (x:=5/2) hc (by decide) rfl w.c (by rw [w.cz]; rfl) (by linarith) (by linarith)

theorem four_spans {x : ℝ} (l : -2 ≤ x) (r : x ≤ 2) : ∃ i : I, |x - h i| ≤ 1/2 := by
  by_cases a : x ≤ -1
  · exact ⟨0,by rw [gh0,abs_le]; constructor <;> linarith⟩
  by_cases b : x ≤ 0
  · exact ⟨1,by rw [gh1,abs_le]; constructor <;> linarith⟩
  by_cases c : x ≤ 1
  · exact ⟨2,by rw [gh2,abs_le]; constructor <;> linarith⟩
  exact ⟨3,by rw [gh3,abs_le]; constructor <;> linarith⟩

theorem band_avoid (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (a : |uu z| ≤ 2) (l : -1929/1000 ≤ vv z) (r : vv z ≤ -1071/1000) :
    ¬(F k).inner z := by
  obtain ⟨i,g⟩ := four_spans (abs_le.mp a).1 (abs_le.mp a).2
  obtain ⟨j,w,b,d,e⟩ := row s p i
  apply miss p f w (slot_border _ (row_slot i))
  apply closed_diag (p.1 j).1 b
  · rwa [d]
  · rw [abs_le]
    constructor <;> linarith only [l,r,(abs_le.mp e).1,(abs_le.mp e).2]

end Gobel.Equality
#print axioms Gobel.Equality.wall_avoid
#print axioms Gobel.Equality.band_avoid
