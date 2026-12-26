import WidePrice

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

def Ground (A : Tile) (x L : ℝ) :=
  A.unit ∧ A.fits L ∧ Box A.z (loc x (1/2)) (1/20)

def Paid (q : V) := Gain (q.1-(elbow answer).1) (q.2-(elbow answer).2)

theorem arm_gain (p : L<answer) (a : Ground A (1/2) L) (b : Ground B (3/2) L)
    (c : Ground C (5/2) L) (j : Apart A B) (k : Apart B C) :
    ∃ q, C.closed q ∧ Paid q := by
  obtain ⟨u,e,s⟩ := pick_flat a.1 a.2.1 p.le a.2.2
  obtain ⟨v,f,t⟩ := pick_flat b.1 b.2.1 p.le b.2.2
  obtain ⟨w,g,r⟩ := pick_flat c.1 c.2.1 p.le c.2.2
  have h : End L ⟨A.z,u⟩ ⟨B.z,v⟩ ⟨C.z,w⟩ :=
    ⟨s,t,r,fun y m n => j y ((same_open a.1 e _).mp m) ((same_open b.1 f _).mp n),
      fun y m n => k y ((same_open b.1 f _).mp m) ((same_open c.1 g _).mp n)⟩
  exact ⟨toe ⟨C.z,w⟩,(same_box c.1 g _).mp (toe_closed _),slope_cost h p⟩

theorem flip_offer (h : (flipTile A).closed u) : A.closed (rev u) := by
  obtain ⟨r,s,k,t,rfl⟩ := h
  refine ⟨-s,-r,?_,?_,?_⟩
  · rw [abs_neg];exact t
  · rw [abs_neg];exact k
  · ext <;> simp [flipTile,rev,Tile.point,J] <;> ring

theorem offer (q : Paid v) (h : Box u (pt (-(3/2)) (-(3/2))) (1/20))
    (al : 1/4≤a) (au : a≤1) (bl : 1/4≤b) (bu : b≤1) :
    |dot (J (a,b)) (v-u)| < 1/2 ∧ dot (a,b) (v-u) < 1/2 ∧
      0 < dot (a,b) (v-elbow answer) := by
  obtain ⟨f,g⟩ := h
  obtain ⟨xmin,xmax,ymin,ymax,k⟩ := q
  have step := k a b al au bl bu
  simp only [pt,diag,J,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,abs_le] at f g
  simp only [elbow,answer] at xmin xmax ymin ymax
  have x : -(1/2)<v.1-u.1 ∧ v.1-u.1≤0 := by
    constructor <;> linarith only [xmin,xmax,f.1,f.2,rr.1,rr.2]
  have y : -(1/2)<v.2-u.2 ∧ v.2-u.2≤0 := by
    constructor <;> linarith only [ymin,ymax,g.1,g.2,rr.1,rr.2]
  have mx {i j : ℝ} (s : -(1/2) < i ∧ i≤0) (p : 1/4≤j) (r : j≤1) :
      -(1/2)<j*i ∧ j*i≤0 := by
    have z : 0≤j := by linarith only [p]
    exact ⟨s.1.trans_le (by linarith only [mul_le_mul_of_nonpos_right r s.2]),
      mul_nonpos_of_nonneg_of_nonpos z s.2⟩
  refine ⟨?_,?_,step⟩
  · simp only [dot,J,Prod.fst_sub,Prod.snd_sub,abs_lt]
    constructor <;> linarith only [(mx x bl bu).1,(mx x bl bu).2,(mx y al au).1,(mx y al au).2]
  · change a*(v.1-u.1)+b*(v.2-u.2)<1/2
    linarith only [(mx x al au).2,(mx y bl bu).2]

end Wide

end Gobel
