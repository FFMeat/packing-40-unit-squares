import NearGate

noncomputable section
namespace Gobel
open Sq29

/- Each map reselects an equivalent first axis of the transformed tile. -/
def cw (v : V) : V := (v.2,-v.1)
def sw (v : V) : V := (v.2,v.1)
def cwT (A : Tile) : Tile := ⟨cw A.z,A.u⟩
def swT (A : Tile) : Tile := ⟨sw A.z,(A.u.1,-A.u.2)⟩

variable {v w u z : V} {A B : Tile} {L : ℝ}

theorem cw_pt (s t : ℝ) : cw (pt s t) = pt t (-s) := by
  ext <;> simp [cw,pt,diag,J]; ring

theorem close_cw (h : Close v w) : Close (cw v) (cw w) := by
  simp only [Close,Box,cw,neg_sub_neg,abs_sub_comm w.1 v.1]
  exact ⟨h.2,h.1⟩

theorem cw_closed (h : (cwT A).closed v) : A.closed (J v) := by
  obtain ⟨r,s,k,t,rfl⟩ := h
  refine ⟨-s,r,by simpa using t,k,?_⟩
  ext <;> simp [cwT,cw,Tile.point,J] <;> ring

theorem cw_inner (h : (cwT A).inner v) : A.inner (J v) := by
  obtain ⟨r,s,k,t,rfl⟩ := h
  refine ⟨-s,r,by simpa using t,k,?_⟩
  ext <;> simp [cwT,cw,Tile.point,J] <;> ring

theorem cw_apart (g : Apart A B) : Apart (cwT A) (cwT B) :=
  fun _ a b => g _ (cw_inner a) (cw_inner b)

theorem cw_fits (h : A.fits L) : (cwT A).fits L := by
  intro v k
  have q := h _ (cw_closed k)
  exact ⟨q.2,by simpa [J] using q.1⟩

theorem sw_closed (h : (swT A).closed v) : A.closed (sw v) := by
  obtain ⟨r,s,k,t,rfl⟩ := h
  refine ⟨s,r,t,k,?_⟩
  ext <;> simp [swT,sw,Tile.point,J] <;> ring

theorem sw_inner (h : (swT A).inner v) : A.inner (sw v) := by
  obtain ⟨r,s,k,t,rfl⟩ := h
  refine ⟨s,r,t,k,?_⟩
  ext <;> simp [swT,sw,Tile.point,J] <;> ring

theorem sw_apart (g : Apart A B) : Apart (swT A) (swT B) :=
  fun _ a b => g _ (sw_inner a) (sw_inner b)

theorem sw_fits (h : A.fits L) : (swT A).fits L := by
  intro v k
  have q := h _ (sw_closed k)
  exact ⟨q.2,q.1⟩

theorem sw_near {x y : ℝ} (a : Near A (loc x y) ex) : Near (swT A) (loc y x) ex := by
  refine ⟨?_,⟨a.pos.2,a.pos.1⟩,⟨a.dir.1,?_⟩⟩
  · simpa [Tile.unit,dot,swT] using a.valid
  · simpa [swT,ex] using a.dir.2

theorem flip_sw (A : Tile) : flipTile (swT (cwT (cwT A))) = A := by
  simp [flipTile,swT,cwT,cw,sw,rev]

theorem sw_sw (A : Tile) : swT (swT A) = A := by simp [swT,sw]

end Gobel
