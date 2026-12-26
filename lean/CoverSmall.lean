import CoverCells

/-! The covering lemma, analytic part: a tile that is turned by a small angle. The marks stand in rows at the distance 3352000, in a row at the
distance 3886400 < 2·1946000. Let `t` be the height of the centre above the nearest row, `g` the distance along the first axis of the tile from a
mark of the row and `v` the distance along the second axis. Along the row `g` falls in steps of at most `2·1946000`, so `|g| ≤ 1946000` for one of
the marks, and the walls keep the centre away from the ends of the row. The identity `c v = t - s g` bounds `v`. Method of case 29. -/
namespace Sq29.Global
noncomputable section

variable {c s X Y y : ℝ}

theorem cos_large (n : c^2+s^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ 1/10) : 99/100 ≤ c ∧ c ≤ 1 := by
  have h2 : s^2 ≤ 1/100 := by rw [← sq_abs]; nlinarith only [hs, abs_nonneg s]
  constructor
  · by_contra! h; nlinarith only [n, h2, h, hc]
  · by_contra! h; nlinarith only [n, h, sq_nonneg s]

/-- the second distance from the first one -/
theorem second_low {x : ℝ} (n : c^2+s^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ 1/10) (t : |Y-y| ≤ 1676000)
    (g : |c*(X-x)+s*(Y-y)| ≤ 1946000) : |(-s)*(X-x)+c*(Y-y)| ≤ 1946000 := by
  have c1 := (cos_large n hc hs).1
  have key : c*((-s)*(X-x)+c*(Y-y)) = (Y-y) - s*(c*(X-x)+s*(Y-y)) := by linear_combination (Y-y)*n
  have h : |s*(c*(X-x)+s*(Y-y))| ≤ 1/10*1946000 := by rw [abs_mul]; exact mul_le_mul hs g (abs_nonneg _) (by norm_num)
  have a := abs_le.mp t
  have b := abs_le.mp h
  rw [abs_le]
  constructor <;> nlinarith only [key,a.1,a.2,b.1,b.2,c1]

/-- the walls: the coordinate along the first axis at the end of a row with six marks -/
theorem row_end (n : c^2+s^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ 1/10) (wx : |X| + 2000000*(c+|s|) ≤ 13656860) (t : |Y-y| ≤ 1676000) :
    |c*X+s*(Y-y)| ≤ 1946000+9716000*c := by
  have c1 := (cos_large n hc hs).1
  have h0 := abs_nonneg s
  have x1 : |c*X| ≤ c*(13656860-2000000*(c+|s|)) := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (by linarith only [wx]) hc
  have x2 : |s*(Y-y)| ≤ |s| * 1676000 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left t h0
  refine (abs_add_le _ _).trans ?_
  nlinarith only [x1, x2, mul_nonneg (sub_nonneg.mpr c1) h0, h0, sq_nonneg (c-985/1000)]

theorem row6 (n : c^2+s^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ 1/10) (wx : |X| + 2000000*(c+|s|) ≤ 13656860) (t : |Y-y| ≤ 1676000) :
    ∃ x ∈ ([-9716000,-5829600,-1943200,1943200,5829600,9716000] : List ℤ), |c*(X-x)+s*(Y-y)| ≤ 1946000 := by
  obtain ⟨e1,e2⟩ := abs_le.mp (row_end n hc hs wx t)
  have c2 := (cos_large n hc hs).2
  set g := c*X+s*(Y-y) with hg
  have e (x : ℤ) : c*(X-x)+s*(Y-y) = g - c*x := by rw [hg]; ring
  rcases le_total g (c*(-9716000)+1946000) with h0|h0
  · exact ⟨-9716000, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h0, e1, hc]⟩
  rcases le_total g (c*(-5829600)+1946000) with h1|h1
  · exact ⟨-5829600, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h1, h0, c2]⟩
  rcases le_total g (c*(-1943200)+1946000) with h2|h2
  · exact ⟨-1943200, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h2, h1, c2]⟩
  rcases le_total g (c*(1943200)+1946000) with h3|h3
  · exact ⟨1943200, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h3, h2, c2]⟩
  rcases le_total g (c*(5829600)+1946000) with h4|h4
  · exact ⟨5829600, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h4, h3, c2]⟩
  · exact ⟨9716000, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h4, e2, c2, hc]⟩

theorem row7 (n : c^2+s^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ 1/10) (wx : |X| + 2000000*(c+|s|) ≤ 13656860) (t : |Y-y| ≤ 1676000) :
    ∃ x ∈ ([-11659200,-7772800,-3886400,0,3886400,7772800,11659200] : List ℤ), |c*(X-x)+s*(Y-y)| ≤ 1946000 := by
  obtain ⟨e1,e2⟩ := abs_le.mp (row_end n hc hs wx t)
  have c2 := (cos_large n hc hs).2
  set g := c*X+s*(Y-y) with hg
  have e (x : ℤ) : c*(X-x)+s*(Y-y) = g - c*x := by rw [hg]; ring
  rcases le_total g (c*(-11659200)+1946000) with h0|h0
  · exact ⟨-11659200, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h0, e1, hc]⟩
  rcases le_total g (c*(-7772800)+1946000) with h1|h1
  · exact ⟨-7772800, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h1, h0, c2]⟩
  rcases le_total g (c*(-3886400)+1946000) with h2|h2
  · exact ⟨-3886400, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h2, h1, c2]⟩
  rcases le_total g (c*(0)+1946000) with h3|h3
  · exact ⟨0, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h3, h2, c2]⟩
  rcases le_total g (c*(3886400)+1946000) with h4|h4
  · exact ⟨3886400, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h4, h3, c2]⟩
  rcases le_total g (c*(7772800)+1946000) with h5|h5
  · exact ⟨7772800, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h5, h4, c2]⟩
  · exact ⟨11659200, by decide, by rw [e, abs_le]; push_cast; constructor <;> linarith only [h5, e2, c2, hc]⟩

/-- a tile with a small turn to the left or to the right -/
theorem cover_tilt (n : c^2+s^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ 1/10) (wx : |X| + 2000000*(c+|s|) ≤ 13656860) (wy : |Y| + 2000000*(c+|s|) ≤ 13656860) :
    ∃ p ∈ marks, |c*(X-p.1)+s*(Y-p.2)| ≤ 1946000 ∧ |(-s)*(X-p.1)+c*(Y-p.2)| ≤ 1946000 := by
  have big : 1 ≤ c+|s| := by
    have h2 : |s|^2 = s^2 := sq_abs s
    nlinarith only [n, h2, hc, abs_nonneg s, mul_nonneg hc (abs_nonneg s)]
  obtain ⟨y1,y2⟩ := abs_le.mp (show |Y| ≤ 11656860 by linarith only [wy, big])
  have at6 (y : ℤ) (m : ∀ x ∈ ([-9716000,-5829600,-1943200,1943200,5829600,9716000] : List ℤ), (x,y) ∈ marks) (t : |Y-y| ≤ 1676000) :
      ∃ p ∈ marks, |c*(X-p.1)+s*(Y-p.2)| ≤ 1946000 ∧ |(-s)*(X-p.1)+c*(Y-p.2)| ≤ 1946000 := by
    obtain ⟨x,hx,h⟩ := row6 n hc hs wx t
    exact ⟨(x,y), m x hx, h, second_low n hc hs t h⟩
  have at7 (y : ℤ) (m : ∀ x ∈ ([-11659200,-7772800,-3886400,0,3886400,7772800,11659200] : List ℤ), (x,y) ∈ marks) (t : |Y-y| ≤ 1676000) :
      ∃ p ∈ marks, |c*(X-p.1)+s*(Y-p.2)| ≤ 1946000 ∧ |(-s)*(X-p.1)+c*(Y-p.2)| ≤ 1946000 := by
    obtain ⟨x,hx,h⟩ := row7 n hc hs wx t
    exact ⟨(x,y), m x hx, h, second_low n hc hs t h⟩
  rcases le_total Y (-8380000) with k0|k0
  · exact at6 (-10056000) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k0, y1])
  rcases le_total Y (-5028000) with k1|k1
  · exact at7 (-6704000) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k0, k1])
  rcases le_total Y (-1676000) with k2|k2
  · exact at6 (-3352000) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k1, k2])
  rcases le_total Y (1676000) with k3|k3
  · exact at7 (0) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k2, k3])
  rcases le_total Y (5028000) with k4|k4
  · exact at6 (3352000) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k3, k4])
  rcases le_total Y (8380000) with k5|k5
  · exact at7 (6704000) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k4, k5])
  · exact at6 (10056000) (by decide) (by rw [abs_le]; push_cast; constructor <;> linarith only [k5, y2])

theorem cover_low {a : Tile} {L : ℝ} (hu : a.unit) (fit : a.fits L) (hf : first a.u) (hL : L ≤ board) (h : a.u.2 ≤ 1/10) :
    ∃ p ∈ marks, Ownable a p := by
  obtain ⟨wx,wy⟩ := wall_box fit hf hL
  have n : a.u.1^2+a.u.2^2 = 1 := by have : a.u.1*a.u.1+a.u.2*a.u.2 = 1 := hu; linarith only [this]
  have e := abs_of_nonneg hf.2
  obtain ⟨p,hp,h1,h2⟩ := cover_tilt (X := (center a).1) (Y := (center a).2) n hf.1 (by rw [e]; exact h) (by rw [e]; exact wx) (by rw [e]; exact wy)
  exact ⟨p,hp,h1,h2⟩

theorem cover_high {a : Tile} {L : ℝ} (hu : a.unit) (fit : a.fits L) (hf : first a.u) (hL : L ≤ board) (h : a.u.1 ≤ 1/10) :
    ∃ p ∈ marks, Ownable a p := by
  obtain ⟨wx,wy⟩ := wall_box fit hf hL
  have n : a.u.2^2+(-a.u.1)^2 = 1 := by have : a.u.1*a.u.1+a.u.2*a.u.2 = 1 := hu; linarith only [this]
  have e : |(-a.u.1)| = a.u.1 := by rw [abs_neg]; exact abs_of_nonneg hf.1
  obtain ⟨p,hp,h1,h2⟩ := cover_tilt (X := (center a).1) (Y := (center a).2) n hf.2 (by rw [e]; exact h) (by rw [e, add_comm a.u.2]; exact wx) (by rw [e, add_comm a.u.2]; exact wy)
  refine ⟨p,hp,?_,?_⟩
  · have : dot a.u (center a - vec p) = -(-a.u.1)*((center a).1-p.1)+a.u.2*((center a).2-p.2) := by
      simp only [dot, vec, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact h2
  · have : dot (J a.u) (center a - vec p) = -(a.u.2*((center a).1-p.1)+(-a.u.1)*((center a).2-p.2)) := by
      simp only [dot, J, vec, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, abs_neg]; exact h1

end
end Sq29.Global
