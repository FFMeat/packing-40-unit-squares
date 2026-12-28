# The packing of 40 unit squares is the only one

Let $L_0=4+2\sqrt2$, the least side of a square that holds 40 unit squares.

**Theorem** (`CheckForty.minimum_and_uniqueness`, `Packing40.eq_gobel`). If 40 unit squares with disjoint interiors lie in a square of side $L_0$, they are the 40 squares of Göbel's packing.

So two packings of side $L_0$ always consist of the same 40 sets, only the numbering can differ. A turned or reflected packing is no exception, since Göbel's packing has all symmetries of the large square. In Lean ([lean/Consumer40.lean](lean/Consumer40.lean), written only with notions of Mathlib):

```lean
theorem minimum_and_uniqueness :
    IsLeast {L : ℝ | ∃ o t, legal L (pieces o t)} (4+2*Real.sqrt 2) ∧
    ∀ o t a b, legal (4+2*Real.sqrt 2) (pieces o t) → legal (4+2*Real.sqrt 2) (pieces a b) →
      ∃ σ : Fin 40 ≃ Fin 40, ∀ i, pieces o t i = pieces a b (σ i)
```

`pieces o t i` is the closed unit square with a corner at `o i`, turned by the angle `t i`. `legal L` says that all 40 lie in $[0,L]^2$ and that their interiors are disjoint in pairs.

## Proof

This goes on where [the first proof](../PROOF.md) ends and uses its words: the *board* is the large square, a *tile* is a unit square with a centre and an angle. Coordinates $x,y$ are counted from the lower left corner of the board. The names in `code` are theorems in [lean/](lean/). Every step is proved there.

### 1. Ten boxes become 32

No new computation is needed. The search of the first proof holds for every side up to 6.82843, and $L_0=6.828427\ldots$ is smaller. It says: in every packing of side $L_0$ each of the ten boxes of side 1/10 contains the centre of a tile (`windows`).

A quarter turn or a reflection of the board makes another packing of side $L_0$, for which the same holds. So the images of the ten boxes contain centres too. Together these are 32 boxes, 20 at the walls and 12 around the edge of the tilted block. The centres of two tiles are at least 1 apart (`gap`), so each box contains only one.

![The 32 boxes, the area that their tiles cover, and the eight places that are left](../figures/uniqueness.svg)

*Black: the ten boxes of the search. White: their images. The blue area is covered by the 32 tiles in any case. Red: the only places for the centres of the other eight tiles. Grey: Göbel's packing.*

### 2. The line of length four has no slack

Take the line from $P=(3,1)$ to $R=(L_0-1,L_0-3)$ from section 5 of the first proof, now on the board of side $L_0$ itself. Its length is exactly 4. The estimates used there remain true with $\le$ in place of $<$. The upper right corner of the third bottom tile is $P$ or lies strictly beyond $P$ (`upright_or_paid`), and the same holds at $R$. Between them lie four chords of length at least 1. So everything must be exact (`lock_row`, `ten`):

- The four tilted tiles stand at exactly 45°, and their positions *along* the line are exact.
- The three bottom tiles are upright, with centres at $x=\frac12,\frac32,\frac52$. The third one also has the exact height $\frac12$.

Only slides are left: the first two bottom tiles could be up to 0.05 too high, the tilted tiles could be up to 0.071 off *across* the line. By symmetry this holds for all 32 tiles.

### 3. Eight places for eight tiles

In spite of these slides the 32 tiles certainly cover the blue area: at each wall the depths from 0.05 to 1, for the first and the last 3 units, and at each side of the tilted block a band of length 4 (`wall_avoid`, `band_avoid`). No other tile has an interior point there. Since a tile contains the disk of radius 1/2 around its centre, the centres of the other tiles can only be in the red places (`classify`):

- four corner places, $1.5\le x\le1.9$, $1.5\le y\le1.9$ and the images of this square,
- a place in the middle, at most 0.571 from the centre of the board in both directions of the tilted block. We cut it into four quarters.

Each of these eight places has a diameter less than 1, so it contains at most one centre. There are 40 tiles and $32+8=40$ places. So every place contains exactly one centre (`full`).

### 4. No slide is possible

Look at the lower left corner of the board. In Göbel's packing the edge of the tilted block lies on the line $x+y=4$ there. Its midpoint $(2,2)$ is a corner of the two middle tiles of this side.

1. **The corner tile reaches almost to $(2,2)$.** Let its centre be $(x,y)$ and its angle $\theta$, and let $m=|\cos\theta|+|\sin\theta|\ge1$. This is its width and its height. It does not enter the blue strips at the walls, so $x,y\ge1+\frac m2$ (`safe_both`). A point is inside the tile if both its coordinates differ from $x$ and $y$ by at most $t$, where $mt<\frac12$. This holds for all points $(r,r)$ with $1.9\le r<2$ (`inner_sliver`), with $t=r-1-\frac m2<1-\frac m2$, because

   $$m\left(1-\tfrac m2\right)=\tfrac12-\tfrac12(m-1)^2\le\tfrac12.$$

2. **No slide outwards.** If one of the two middle tiles were further out, its corner would be a point $(r,r)$ with $1.9\le r<2$, inside the corner tile (`no_outward`).
3. **The four tiles in the middle.** Suppose the centre of one of them were more than $\frac12$ away from the centre of the board in a direction of the block. Then this tile would enter one of the middle tiles of that side, which are not further out than they should be. So the four centres lie in a square of side 1 (`tight`). They are at least 1 apart, so they are its four corners (`FourPoints.unit`).
4. **No slide inwards.** The middle tiles of the sides now have a tile right behind them, whose centre is at least 1 away. So they are exact (`no_inward`).
5. **The corner tile is exact.** The points of the line $x+y=4$ with $|x-y|\le1$ belong to the middle tiles of the side, so they are not inside the corner tile. For $t=\frac12(4-x-y)$ the point $(x+t,y+t)$ is one of them, hence $mt\ge\frac12$. But $t\le1-\frac m2$ by step 1. The formula above gives $m=1$, and then $x=y=\frac32$ (`seam_exact`).
6. **The others.** The second bottom tile has the corner tile above it, at a distance of at least 1, so its height is $\frac12$ (`bottom1`). The first one stands at two walls, the tiles in the corners of the block belong to two of its sides. For these section 2 gives both coordinates (`bottom0`, `grid0`).

So all 40 centres are those of Göbel's packing (`every`).

### 5. The centres determine the tiles

If two tiles have disjoint interiors and their centres are exactly 1 apart, the line between the centres is parallel to sides of both (`Touch.unit_contact`). In Göbel's packing every tile has a neighbour at distance 1 in the direction of its own sides. So the centres determine all angles up to quarter turns, and with them the tiles (`Touch.by_centres`). ∎

## What has to be trusted

The same as for the first theorem. `minimum_and_uniqueness` depends on exactly the 2,649 axioms in [../results/axioms.txt](../results/axioms.txt), 2,646 of them from `native_decide`. They enter only at `windows`. All of sections 2 to 5 is proved with the three usual axioms of Lean. No one outside this project has reviewed the proof yet.

## Check it

First run `check.py sample` or `check.py full` as described in [../README.md](../README.md). Then, in the main folder:

```sh
python3 uniqueness/check.py work/sample
python3 uniqueness/check.py work/sample kernels
```

The first command compiles the 16 files in [lean/](lean/) and compares the axioms of all theorems. The second also gives the result to `leanchecker` and `nanoda`, with tests that must fail, as [../kernel.py](../kernel.py) does for the first theorem. With one process they took 41 seconds and 9 minutes on a Mac and needed up to 2.8 GB of memory. [check-mac.log](check-mac.log) is the output of the second, on the result of `check.py sample 4`. On Linux they have not been run yet.

## Related results

[Friedman's survey](https://erich-friedman.github.io/papers/squares/squares.html) says that the packing is rigid, without a proof. [The Squares Project](https://squaremath.org/cases/40.html) lists this as undetermined (read on 29 December 2026). It follows from uniqueness: there is no other packing of this side, neither near nor far.

Uniqueness is also proved for the best packings of [5 squares](https://squaremath.org/cases/5.html) (Mohsen Karimi) and, up to turns and reflections, of [11 squares](https://squaremath.org/cases/11.html) (Levy after Ahmed) and [28 squares](https://github.com/FFMeat/packing-28-unit-squares) (this project).
