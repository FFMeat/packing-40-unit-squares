import Sq29.Global.Assignment
import Mathlib.Data.List.Sort

/-! The covering lemma, part of the cells: for a tile whose turn lies in a small interval, a finite sweep in two rotated coordinates shows that
a mark lies near to the centre. The text is the one of the proof for 29 tiles, with other constants. -/
namespace Sq29.Global

structure Frame where
  c : ℤ
  d : ℤ
  h : ℤ
  a : ℤ
  r : ℤ
  deriving Repr

namespace Frame

structure Inside (q : Frame) (x y : ℝ) : Prop where
  north : |q.c * x - q.d * y| ≤ q.h
  east : |q.d * x + q.c * y| ≤ q.h
  hor : |x| < q.a
  ver : |y| < q.a
  hc : 0 ≤ (q.c : ℝ)
  hd : 0 ≤ (q.d : ℝ)

def hit (q : Frame) (x y : ℝ) (p : Z2) : Prop :=
  |x - p.1| ≤ q.r ∧ |y - p.2| ≤ q.r

def gap (q : Frame) (l z b t : ℤ) : Bool :=
  decide (t ≤ b ∨ q.h < q.c*l - q.d*t ∨ q.c*z - q.d*b < -q.h ∨
    q.h < q.d*l + q.c*b ∨ q.d*z + q.c*t < -q.h)

theorem gap_sound {q : Frame} {x y : ℝ} (h : q.Inside x y) {l z b t : ℤ}
    (hl : (l : ℝ) ≤ x) (hz : x ≤ z) (hb : (b : ℝ) < y) (ht : y < t)
    (test : q.gap l z b t = true) : False := by
  have lo := (abs_le.mp h.north).1
  have hi := (abs_le.mp h.north).2
  have lo' := (abs_le.mp h.east).1
  have hi' := (abs_le.mp h.east).2
  simp only [gap, decide_eq_true_eq] at test
  rcases test with e | e | e | e | e
  · exact (not_lt_of_ge (show (t : ℝ) ≤ b by exact_mod_cast e)) (hb.trans ht)
  · have a : (q.h : ℝ) < q.c * (l : ℝ) - q.d * (t : ℝ) := by exact_mod_cast e
    exact a.not_ge ((sub_le_sub (mul_le_mul_of_nonneg_left hl h.hc)
      (mul_le_mul_of_nonneg_left ht.le h.hd)).trans hi)
  · have a : q.c * (z : ℝ) - q.d * (b : ℝ) < -(q.h : ℝ) := by exact_mod_cast e
    exact a.not_ge (lo.trans (sub_le_sub (mul_le_mul_of_nonneg_left hz h.hc)
      (mul_le_mul_of_nonneg_left hb.le h.hd)))
  · have a : (q.h : ℝ) < q.d * (l : ℝ) + q.c * (b : ℝ) := by exact_mod_cast e
    exact a.not_ge ((add_le_add (mul_le_mul_of_nonneg_left hl h.hd)
      (mul_le_mul_of_nonneg_left hb.le h.hc)).trans hi')
  · have a : q.d * (z : ℝ) + q.c * (t : ℝ) < -(q.h : ℝ) := by exact_mod_cast e
    exact a.not_ge (lo'.trans (add_le_add (mul_le_mul_of_nonneg_left hz h.hd)
      (mul_le_mul_of_nonneg_left ht.le h.hc)))

def column (q : Frame) (l z : ℤ) : List Z2 → ℤ → Bool
  | [], b => q.gap l z b q.a
  | p :: ps, b =>
    if p.1 - q.r ≤ l ∧ z ≤ p.1 + q.r then
      q.gap l z b (min q.a (p.2 - q.r)) &&
      q.column l z ps (max b (p.2 + q.r))
    else q.column l z ps b

theorem column_sound {q : Frame} {x y : ℝ} (h : q.Inside x y) {l z : ℤ}
    (hl : (l : ℝ) ≤ x) (hz : x ≤ z)
    (ps : List Z2) (b : ℤ) (hb : (b : ℝ) < y)
    (test : q.column l z ps b = true) : ∃ p ∈ ps, q.hit x y p := by
  induction ps generalizing b with
  | nil =>
    exact (gap_sound h hl hz hb (abs_lt.mp h.ver).2 test).elim
  | cons p ps ih =>
    rw [column] at test
    split at test
    next hx =>
      obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp test
      have hlow : (↑p.2 : ℝ) - q.r ≤ y := by
        by_contra! hlt
        have hy : y < (↑(min q.a (p.2 - q.r)) : ℝ) := by
          push_cast
          exact lt_min (abs_lt.mp h.ver).2 hlt
        exact gap_sound h hl hz hb hy ha
      by_cases hi : y ≤ (↑p.2 : ℝ) + q.r
      · have h1 : (↑p.1 : ℝ) - q.r ≤ l := by exact_mod_cast hx.1
        have h2 : (↑z : ℝ) ≤ (↑p.1 : ℝ) + q.r := by exact_mod_cast hx.2
        refine ⟨p,List.mem_cons_self,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
      · have hnext : (↑(max b (p.2 + q.r)) : ℝ) < y := by
          push_cast
          exact max_lt hb (not_le.mp hi)
        obtain ⟨p',hp,hit⟩ := ih _ hnext hc
        exact ⟨p',List.mem_cons_of_mem _ hp,hit⟩
    next =>
      obtain ⟨p',hp,hit⟩ := ih b hb test
      exact ⟨p',List.mem_cons_of_mem _ hp,hit⟩

def sweep (q : Frame) (pts : List Z2) : List ℤ → ℤ → Bool
  | [], l => q.column l q.a pts (-q.a)
  | z :: zs, l => if l < z ∧ z < q.a then
      q.column l z pts (-q.a) && q.sweep pts zs z
    else q.sweep pts zs l

theorem sweep_sound {q : Frame} {x y : ℝ} (h : q.Inside x y)
    (pts : List Z2) (cuts : List ℤ) (l : ℤ) (hl : (l : ℝ) ≤ x)
    (test : q.sweep pts cuts l = true) : ∃ p ∈ pts, q.hit x y p := by
  have hb : (↑(-q.a) : ℝ) < y := by simpa using (abs_lt.mp h.ver).1
  induction cuts generalizing l with
  | nil => exact column_sound h hl (abs_lt.mp h.hor).2.le pts _ hb test
  | cons z zs ih =>
    rw [sweep] at test
    split at test
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      rcases le_total x (z : ℝ) with hz | hz
      · exact column_sound h hl hz pts _ hb a
      · exact ih z hz b
    · exact ih l hl test

def cuts (q : Frame) (pts : List Z2) : List ℤ :=
  (pts.flatMap (fun p => [p.1 - q.r,p.1 + q.r])).insertionSort (fun a b => a ≤ b)

def check (q : Frame) (pts : List Z2) : Bool :=
  q.sweep (pts.insertionSort (fun a b => a.2 ≤ b.2)) (q.cuts pts) (-q.a)

theorem check_sound {q : Frame} {x y : ℝ} (h : q.Inside x y)
    (pts : List Z2) (test : q.check pts = true) : ∃ p ∈ pts, q.hit x y p := by
  have hl : (↑(-q.a) : ℝ) ≤ x := by simpa using (abs_lt.mp h.hor).1.le
  unfold check at test
  obtain ⟨p,hp,ok⟩ := sweep_sound h _ _ _ hl test
  exact ⟨p,(List.mem_insertionSort _).mp hp,ok⟩

end Frame
def transform (c d : ℤ) (p : Z2) : Z2 := (c*p.1 + d*p.2, c*p.2 - d*p.1)

def boundH (c d e w : ℤ) : ℤ :=
  min (e*11656860) (e*13656860 - 2000000*(c+d) + (4000000*w*e+4095)/4096) * e

def frame (c d e w : ℤ) : Frame :=
  let h := boundH c d e w
  ⟨c,d,h,h*(c+d)/(e*e)+1,1946000*e*4096/(4096+w)⟩

def trigC (m : ℤ) : ℤ := 8192^2 - m^2
def trigD (m : ℤ) : ℤ := 16384*m
def trigE (m : ℤ) : ℤ := 8192^2 + m^2

/-- Each rounded bound is checked directly in the direction needed. -/
def certified (c d e w : ℤ) (q : Frame) : Bool :=
  decide (q.c = c ∧ q.d = d ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 < e ∧
    0 ≤ q.r ∧ q.r*(4096+w) ≤ 1946000*e*4096 ∧
    q.h*(c+d) < e^2*q.a ∧
    (11656860*e^2 ≤ q.h ∨
     e*(4096*(13656860*e - 2000000*(c+d)) + 4000000*w*e) ≤ 4096*q.h))

def runCell (l z : ℤ) : Bool :=
  let c := trigC (l+z)
  let d := trigD (l+z)
  let e := trigE (l+z)
  let q := frame c d e (z-l)
  decide (0 ≤ l ∧ l < z ∧ z ≤ 4096) &&
    certified c d e (z-l) q && q.check (marks.map (transform c d))

def runRange (z : ℤ) : List ℤ → ℤ → Bool
  | [], l => decide (l = z)
  | k :: ks, l => runCell l k && runRange z ks k

def Covers (l z : ℤ) : Prop :=
  ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ z →
    ∃ a b : ℤ, (a : ℝ) ≤ x ∧ x ≤ b ∧ runCell a b = true

theorem cell_edges {l z : ℤ} (h : runCell l z = true) :
    0 ≤ l ∧ l < z ∧ z ≤ 4096 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem range_cover (l z : ℤ) (ks : List ℤ) (ne : ks ≠ [])
    (h : runRange z ks l = true) : Covers l z := by
  intro x hl hz
  induction ks generalizing l with
  | nil => contradiction
  | cons k ks ih =>
    rw [runRange] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rcases le_or_gt x (k : ℝ) with hk|hk
    · exact ⟨l,k,hl,hk,a⟩
    · have notnil : ks ≠ [] := by
        rintro rfl
        simp only [runRange,decide_eq_true_eq] at b
        exact hk.not_ge (b.symm ▸ hz)
      exact ih k notnil b hk.le

theorem combine {l m z : ℤ} (a : Covers l m) (b : Covers m z) : Covers l z := by
  intro x hl hz
  rcases le_total x (m : ℝ) with h|h
  · exact a x hl h
  · exact b x h hz

noncomputable section

def mdir (c d e : ℤ) : V := ((c : ℝ) / e, (d : ℝ) / e)

theorem cde_norm (m : ℤ) : trigC m ^ 2 + trigD m ^ 2 = trigE m ^ 2 := by
  unfold trigC trigD trigE
  ring

theorem cde_dir (m : ℤ) :
    mdir (trigC m) (trigD m) (trigE m) = dir ((m : ℝ) / 8192) := by
  ext <;> simp only [mdir,trigC,trigD,trigE,dir] <;> push_cast <;> field_simp <;> ring

structure Sound (c d e w : ℤ) (q : Frame) : Prop where
  c_def : q.c = c
  d_def : q.d = d
  hc : 0 ≤ (c : ℝ)
  hd : 0 ≤ (d : ℝ)
  he : 0 < (e : ℝ)
  hr : 0 ≤ (q.r : ℝ)
  scale : (q.r : ℝ) * (4096+(w:ℝ)) ≤ 1946000 * (e:ℝ) * 4096
  extent : (q.h : ℝ)*((c:ℝ)+(d:ℝ)) < (e:ℝ)^2 * q.a
  wall : 11656860 * (e:ℝ)^2 ≤ q.h ∨
    (e:ℝ)*(4096*(13656860*(e:ℝ) - 2000000*((c:ℝ)+(d:ℝ))) +
      4000000*(w:ℝ)*(e:ℝ)) ≤ 4096*(q.h:ℝ)

theorem to_sound {c d e w : ℤ} {q : Frame} (h : certified c d e w q = true) :
    Sound c d e w q := by
  simp only [certified,decide_eq_true_eq] at h
  obtain ⟨a,b,hc,hd,he,hr,hs,hh,hw⟩ := h
  exact ⟨a,b,by exact_mod_cast hc,by exact_mod_cast hd,by exact_mod_cast he,
    by exact_mod_cast hr,by exact_mod_cast hs,by exact_mod_cast hh,by exact_mod_cast hw⟩

namespace Sound
variable {c d e w : ℤ} {q : Frame}

theorem wall_cap (h : Sound c d e w q) {u : V} {x : ℝ}
    (hu : dot u u = 1) (hf : first u) (hw : 0 ≤ (w:ℝ) / 4096)
    (close : dot (u - mdir c d e) (u - mdir c d e) ≤ ((w:ℝ) / 4096)^2)
    (hx : |x| + 2000000*(u.1+u.2) ≤ 13656860) :
    (e : ℝ)^2 * |x| ≤ q.h := by
  rcases h.wall with raw | row
  · have cut : |x| ≤ 11656860 := by linarith only [hx,sum_lower hu hf]
    exact (mul_le_mul_of_nonneg_left cut (sq_nonneg (e:ℝ))).trans (by rwa [mul_comm])
  · have bound := sum_close hw close
    simp only [mdir] at bound
    rw [← add_div] at bound
    have he := h.he
    have side : |x| ≤ 13656860 - 2000000*(((c:ℝ)+(d:ℝ))/e - 2*((w:ℝ)/4096)) :=
      by linarith only [hx,bound]
    have lim := mul_le_mul_of_nonneg_left side (sq_nonneg (e:ℝ))
    refine lim.trans ?_
    field_simp
    linarith only [row]

theorem enters (h : Sound c d e w q) (eq : c^2 + d^2 = e^2) (x y : ℝ)
    (hx : (e:ℝ)^2*|x| ≤ q.h) (hy : (e:ℝ)^2*|y| ≤ q.h) :
    q.Inside (c*x + d*y) (c*y - d*x) := by
  have he := h.he
  have en : (c:ℝ)^2 + (d:ℝ)^2 = (e:ℝ)^2 := by exact_mod_cast eq
  have north : (c:ℝ)*(c*x+d*y)-d*(c*y-d*x) = (e:ℝ)^2*x := by
    linear_combination x * en
  have east : (d:ℝ)*(c*x+d*y)+c*(c*y-d*x) = (e:ℝ)^2*y := by
    linear_combination y * en
  have box (u v : ℝ) (hu : (e:ℝ)^2*|u| ≤ q.h) (hv : (e:ℝ)^2*|v| ≤ q.h) :
      |(c:ℝ)*u| + |(d:ℝ)*v| < q.a := by
    rw [abs_mul,abs_mul,abs_of_nonneg h.hc,abs_of_nonneg h.hd]
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos he)).mp
    linarith only [mul_le_mul_of_nonneg_left hu h.hc,mul_le_mul_of_nonneg_left hv h.hd,
      h.extent]
  constructor
  · rw [h.c_def,h.d_def,north,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact hx
  · rw [h.c_def,h.d_def,east,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact hy
  · exact (abs_add_le _ _).trans_lt (box x y hx hy)
  · exact (abs_sub _ _).trans_lt (box y x hy hx)
  · rw [h.c_def]; exact h.hc
  · rw [h.d_def]; exact h.hd

end Sound
def Ownable (a : Tile) (p : Z2) : Prop := InBox a.u (center a - vec p) 1946000

theorem from_frame {c d e w : ℤ} {q : Frame} (hs : Sound c d e w q) (z : V) (p : Z2)
    (h : q.hit (c*z.1 + d*z.2) (c*z.2 - d*z.1) (transform c d p)) :
    InBox (mdir c d e) (z - vec p) ((q.r:ℝ)/e) := by
  have he := hs.he
  simp only [Frame.hit,transform] at h
  push_cast at h
  have a : (e:ℝ) * dot (mdir c d e) (z - vec p) =
      c*z.1 + d*z.2 - ((c:ℝ)*p.1+(d:ℝ)*p.2) := by
    simp only [dot, mdir,vec,Prod.fst_sub,Prod.snd_sub]
    field_simp
    ring
  have b : (e:ℝ) * dot (J (mdir c d e)) (z - vec p) =
      c*z.2 - d*z.1 - ((c:ℝ)*p.2-(d:ℝ)*p.1) := by
    simp only [dot, J,mdir,vec,Prod.fst_sub,Prod.snd_sub]
    field_simp
    ring
  rw [← a, ← b, abs_mul, abs_mul, abs_of_pos he] at h
  simp only [InBox, le_div_iff₀ he]
  simpa only [mul_comm (e:ℝ)] using h

theorem cell_to_tile {c d e w : ℤ} {q : Frame} (hs : Sound c d e w q)
    (norm : c^2 + d^2 = e^2) (unit : dot (mdir c d e) (mdir c d e) = 1)
    (test : q.check (marks.map (transform c d)) = true)
    {a : Tile} {L : ℝ} (hu : a.unit) (fit : a.fits L) (hf : first a.u)
    (hL : L ≤ board) (hw : 0 ≤ (w:ℝ) / 4096)
    (close : dot (a.u - mdir c d e) (a.u - mdir c d e) ≤ ((w:ℝ) / 4096)^2) :
    ∃ p ∈ marks, Ownable a p := by
  obtain ⟨hx,hy⟩ := wall_box fit hf hL
  have x := hs.wall_cap hu hf hw close hx
  have y := hs.wall_cap hu hf hw close hy
  have inside := hs.enters norm _ _ x y
  obtain ⟨p',hp',hit⟩ := Frame.check_sound inside _ test
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hp'
  have result := change_frame hu unit hw close (from_frame hs (center a) p hit)
  have shrink : (1+(w:ℝ)/4096)*((q.r:ℝ)/e) ≤ 1946000 := by
    have he := hs.he
    field_simp
    linarith only [hs.scale]
  exact ⟨p,hp,result.1.trans shrink,result.2.trans shrink⟩

end
end Sq29.Global
