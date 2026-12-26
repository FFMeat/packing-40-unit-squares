import Sq29.Batch

/-! The verified search of `Sq29.Search` for a set of owned marks, given as a mask. Computation only.
A set can be part of the owned marks of a packing, see `Settled.lean`. -/
namespace Sq29.Forty
open Discrete

def fine : Grid := ⟨512, #[
  0,2,5,7,10,12,14,17,19,22,24,26,29,31,34,36,38,41,43,46,48,50,53,55,
  58,60,63,65,67,70,72,75,77,80,82,85,87,89,92,94,97,99,102,104,107,109,112,114,
  117,119,122,124,127,130,132,135,137,140,142,145,148,150,153,155,158,161,163,166,168,171,174,176,
  179,182,185,187,190,193,195,198,201,204,206,209,212,215,218,221,223,226,229,232,235,238,241,244,
  247,250,252,255,258,261,265,268,271,274,277,280,283,286,289,292,296,299,302,305,309,312,315,318,
  322,325,328,332,335,339,342,346,349,353,356,360,363,367,371,374,378,382,385,389,393,397,401,404,
  408,412,416,420,424,428,432,436,441,445,449,453,458,462,466,471,475,480,484,489,493,498,503,507,
  512]⟩

/-- 0 is the grid with 48 ranges of angles, 1 the grid with 96, 2 the grid with 168. -/
def grid (k : Nat) : Grid :=
  match k with
  | 0 => coarse
  | 1 => medium
  | _ => fine

def plan (limit : Nat) : Schedule := ⟨true,22,limit⟩

/-- Unspent nodes if the search closes. -/
def left (t : Table) (limit m : Nat) : Option Nat :=
  classify t (enabled m) marks false (plan limit)

/-- Every set of the list closes. -/
def closes (k limit : Nat) (ms : Array Nat) : Bool :=
  let c := source (grid k)
  inputOK c &&
    let t := table c
    ms.all fun m => (left t limit m).isSome

end Sq29.Forty
