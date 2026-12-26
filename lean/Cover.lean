import CoverCells
import CoverSmall

/-! The covering lemma for the marks: every unit tile inside the board has a mark within the radius in its own maximum norm. -/
namespace Sq29.Global

theorem cells00 : Covers 200 433 :=
  range_cover 200 433 [202, 206, 214, 230, 262, 298, 352, 433] (by decide) (by decide +kernel)

theorem cells01 : Covers 433 930 :=
  range_cover 433 930 [523, 624, 708, 778, 821, 857, 897, 930] (by decide) (by decide +kernel)

theorem cells02 : Covers 930 1082 :=
  range_cover 930 1082 [957, 979, 997, 1017, 1033, 1051, 1066, 1082] (by decide) (by decide +kernel)

theorem cells03 : Covers 1082 1218 :=
  range_cover 1082 1218 [1100, 1115, 1131, 1149, 1164, 1180, 1198, 1218] (by decide) (by decide +kernel)

theorem cells04 : Covers 1218 1435 :=
  range_cover 1218 1435 [1240, 1264, 1291, 1321, 1354, 1381, 1411, 1435] (by decide) (by decide +kernel)

theorem cells05 : Covers 1435 1616 :=
  range_cover 1435 1616 [1462, 1484, 1508, 1528, 1550, 1574, 1594, 1616] (by decide) (by decide +kernel)

theorem cells06 : Covers 1616 1774 :=
  range_cover 1616 1774 [1634, 1654, 1676, 1694, 1714, 1736, 1754, 1774] (by decide) (by decide +kernel)

theorem cells07 : Covers 1774 1946 :=
  range_cover 1774 1946 [1796, 1814, 1834, 1856, 1880, 1900, 1922, 1946] (by decide) (by decide +kernel)

theorem cells08 : Covers 1946 2175 :=
  range_cover 1946 2175 [1973, 2003, 2036, 2063, 2093, 2126, 2153, 2175] (by decide) (by decide +kernel)

theorem cells09 : Covers 2175 2328 :=
  range_cover 2175 2328 [2199, 2219, 2241, 2259, 2279, 2295, 2313, 2328] (by decide) (by decide +kernel)

theorem cells10 : Covers 2328 2460 :=
  range_cover 2328 2460 [2344, 2362, 2377, 2393, 2411, 2426, 2442, 2460] (by decide) (by decide +kernel)

theorem cells11 : Covers 2460 2656 :=
  range_cover 2460 2656 [2480, 2502, 2526, 2553, 2575, 2599, 2626, 2656] (by decide) (by decide +kernel)

theorem cells12 : Covers 2656 3250 :=
  range_cover 2656 3250 [2689, 2738, 2792, 2852, 2942, 3043, 3156, 3250] (by decide) (by decide +kernel)

theorem cells13 : Covers 3250 3663 :=
  range_cover 3250 3663 [3328, 3393, 3447, 3507, 3557, 3599, 3634, 3663] (by decide) (by decide +kernel)

theorem cells14 : Covers 3663 3817 :=
  range_cover 3663 3817 [3687, 3714, 3736, 3754, 3774, 3790, 3803, 3817] (by decide) (by decide +kernel)

theorem cells15 : Covers 3817 3896 :=
  range_cover 3817 3896 [3832, 3844, 3857, 3867, 3878, 3887, 3896] (by decide) (by decide +kernel)

theorem cells : Covers 200 3896 :=
  combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine cells00 cells01) cells02) cells03) cells04) cells05) cells06) cells07) cells08) cells09) cells10) cells11) cells12) cells13) cells14) cells15

noncomputable section
theorem cover_first {a : Tile} {L : ℝ} (hu : a.unit) (fit : a.fits L) (hf : first a.u) (hL : L ≤ board) :
    ∃ p ∈ marks, Ownable a p := by
  obtain ⟨x,hx,hx',ux⟩ := first_param hu hf
  rcases le_total (4096*x) 200 with lo|lo
  · exact cover_low hu fit hf hL (by
      have h : a.u.2 = 2*x/(1+x^2) := by rw [ux]; rfl
      rw [h,div_le_iff₀ (by positivity)]
      nlinarith only [hx,lo,sq_nonneg x])
  rcases le_total 3896 (4096*x) with hi|hi
  · exact cover_high hu fit hf hL (by
      have h : a.u.1 = (1-x^2)/(1+x^2) := by rw [ux]; rfl
      rw [h,div_le_iff₀ (by positivity)]
      nlinarith only [hx',hi,hx])
  obtain ⟨l,z,hl,hz,h⟩ := cells (4096*x) (by exact_mod_cast lo) (by exact_mod_cast hi)
  obtain ⟨_,lt,_⟩ := cell_edges h
  simp only [runCell,Bool.and_eq_true] at h
  obtain ⟨⟨_,cert⟩,test⟩ := h
  have frame_eq := cde_dir (l+z)
  apply cell_to_tile (to_sound cert) (cde_norm _) (by rw [frame_eq,dir_unit]) test hu fit hf hL
  · exact div_nonneg (by exact_mod_cast sub_nonneg.mpr lt.le) (by norm_num)
  · rw [ux,frame_eq]
    apply chord_bound
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- the covering lemma -/
theorem cover {a : Tile} {L : ℝ} (ha : a.unit) (fit : a.fits L) (hL : L ≤ board) : ∃ p ∈ marks, Ownable a p := by
  obtain ⟨v,hv,hf⟩ := first_axis a.u
  obtain ⟨p,hp,ok⟩ := cover_first (a:=withAxis a v) (hv.norm ha) (fits_axis fit hv) hf hL
  refine ⟨p,hp, inBox_iff.mpr ?_⟩
  rw [← axisBox hv]
  exact inBox_iff.mp ok

/-- every tile owns a nearest mark within the radius -/
theorem assign {a : Tile} {L : ℝ} (ha : a.unit) (fit : a.fits L) (hL : L ≤ board) : ∃ i : Label, Owns a i := by
  obtain ⟨p,hp,ok⟩ := cover ha fit hL
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  obtain ⟨i,hi⟩ := Finite.exists_min (score a)
  exact ⟨i, (hi ⟨j.val,j.isLt⟩).trans (inBox_iff.mp ok),hi⟩

end
end Sq29.Global

#print axioms Sq29.Global.assign
