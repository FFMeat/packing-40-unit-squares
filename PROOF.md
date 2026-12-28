# Why 40 unit squares need a side of 4+2√2

The names in `code` are theorems in [lean/](lean/). Every step of the proof below is proved there. Numbers that only describe the cases or the computation, such as the 306,131 classes and the tables in section 4, are not theorems, and the proof does not use them. This text is for reading and is not needed for the check.

Put the origin at the centre of the large square, the *board*, of side $L$. A *tile* is a unit square with a centre and an angle, both arbitrary. Suppose 40 tiles lie in the board with disjoint interiors. We show $L\ge4+2\sqrt2$.

## 1. The packing

Göbel's packing has 24 upright tiles, six in each corner, and a tilted block of 16. It fits into side $4+2\sqrt2$ (`fits_gobel`): the four corner staircases leave a tilted square of side 4 in the middle. A larger board holds it too, so only the lower bound is left.

If $L>6.82843$ there is nothing to do, since $4+2\sqrt2=6.828427\ldots$ is smaller. **From now on $L\le6.82843$.**

## 2. Each tile gets a mark of its own

Fix 45 points, the *marks*: seven rows with 6, 7, 6, 7, 6, 7, 6 points, neighbours in a row 0.9716 apart, rows 0.838 apart, all centred.

![The 45 marks and the tiles that own them](figures/marks.svg)

*Göbel's packing. Each tile is joined to its nearest mark. Five marks (red) are not owned. Three of them, 19, 22 and 25, are nearest to no tile. Marks 15 and 16 are equally near to one tile, 28 and 29 to another. In the figure 15 and 28 are chosen, so 16 and 29 are left. There are four ways to choose.*

Measure the distance from a tile to a mark along the two directions of the sides of the tile and take the larger one. The mark is inside the tile exactly when this distance is less than 1/2.

**Covering lemma** (`Sq29.Global.assign`). *Every unit tile in a board of side at most 6.82843, at any place and any angle, has a mark at distance at most 0.4865.*

For tiles that are almost upright (sine of the angle at most 1/10) this follows from the spacing of the rows and the distance to the walls. The remaining angles are divided into 127 small intervals. For each, a sweep in integers shows that the squares of radius 0.4865 around the marks leave no gap for a centre. The kernel of Lean checks this.

So let every tile *own* its nearest mark. The mark lies strictly inside the tile. Interiors are disjoint, so no two tiles own the same mark. **40 marks are owned and 5 are not.** There are $\binom{45}{5}=1{,}221{,}759$ possible sets of five unused marks, 306,131 up to reflections of the board. We have to exclude all of them, or show $L\ge4+2\sqrt2$.

## 3. The search

Take a set $S$ of marks and ask whether tiles can own all marks of $S$ at once. The other tiles are ignored.

For each mark in $S$ and each of a number of intervals of angles, keep a polygon with integer corners that contains every possible centre of its tile. In the beginning it comes from three facts: the tile lies in the board, its mark is at distance at most 0.4865 and is its nearest one, and the other marks of $S$ are not inside it. Then use the pairs. If two tiles have disjoint interiors, one of their four side directions separates them. For the polygon of one tile and the polygons of the other this gives half planes, at least one of which must hold. Cut the polygon with their union and round outwards. Repeat with all pairs.

- If all polygons of one tile become empty, the case is impossible.
- If nothing changes any more, or after 22 rounds, divide the polygons of one tile by a line and treat both halves in the same way.

All angles are real and all centres are real. The integers only describe regions that are a little too large. A successful search therefore excludes every real position (`Sq29.Forty.settled`):

> *If the search closes for $S$, then in no packing with $L\le6.82843$ are all marks of $S$ owned.*

That the search has this meaning is proved in Lean with the usual axioms, for every input. Only its *running* uses `native_decide`. An unsuccessful search says nothing.

## 4. Many cases at once

If the search closes for $S$, every case whose five unused marks avoid $S$ is excluded, and so are its mirror images. We call $S$ a *group*. If $S$ leaves out $k$ marks, it settles $\binom k5$ sets, and each of its up to three images as many again. Different groups overlap. The largest group here leaves out 23 marks.

The file [groups.txt](lean/groups/groups.txt) lists 54,235 groups.

| Marks left out | Groups | | Intervals of angles | Groups |
| --- | ---: | --- | --- | ---: |
| 5 (a single case) | 44,267 | | 48 | 4,789 |
| 6 to 10 | 7,527 | | 96 | 48,108 |
| 11 to 15 | 2,104 | | 168 | 1,338 |
| 16 to 23 | 337 | | | |

The list was found by a separate program and is not trusted. Lean checks two things:

1. **The search closes for every group.** 2,641 theorems `run0000`, …, one for each module. This is the large computation.
2. **No case is missing** (`none_left`). Run through all sets of five marks. Each must avoid one of the groups or a mirror image of one, or it is one of four exceptions. That this test means what it says is `avoid_sound`.

The four exceptions are the ones of the figure above: 19, 22, 25 and one of 15, 16 and one of 28, 29. They can not be excluded, since the packing exists.

## 5. The four cases of the known packing

![Ten tiles and the line of length four](figures/ten.svg)

Here the search ends in one of two ways (`Sq29.Forty.boxed`). Either a tile has no place left, or the regions have become so small that **each of ten small boxes contains the centre of a tile.** The boxes have side 1/10 and sit at the ten centres of the figure. Nothing is known about the angles, nor about the other 30 tiles. In this situation the bound follows from geometry, without computation:

**Theorem** (`Gobel.Wide.ten_bound`). *If each of the ten boxes contains the centre of a tile, then $L\ge4+2\sqrt2$.*

*Idea.* Fix the frame of the board of side $L_*=4+2\sqrt2$ with the same centre and count coordinates from its lower left corner. Let $P=(3,1)$ and $R=(L_*-1,L_*-3)$. The line from $P$ to $R$ runs at 45° and has length $\sqrt2\,(L_*-4)=4$. Suppose $L<L_*$, so all four walls have moved inwards.

1. **Four chords.** The line crosses each of the four tilted tiles through two opposite sides. Such a chord has length $1/\cos\alpha\ge1$, where $\alpha$ is the angle between the tile and the line. The chords do not overlap. So from the first entry to the last exit it is at least 4.
2. **The first entry comes after $P$.** Look at the three tiles in the bottom row. A horizontal line through them also has three chords of length at least one, and it starts at a wall that has moved to the right. So the third tile reaches past $x=3$. If it is turned a little, its upper right corner may lose some width, but then it gains height, and the exchange is always favourable in the direction that matters. So this corner lies strictly beyond $P$ as seen from the first tilted tile. It can not lie inside that tile, so that tile begins strictly after $P$.
3. **The last exit comes before $R$.** The same argument, reflected, with the three tiles at the right wall.

Then four chords of total length at least 4 lie strictly between two points at distance 4. This is impossible. ∎

The estimates for step 2 are in `WideFlat`, `WideRail`, `WidePrice` and `WideStops`, those that the centres alone force the angles in `WideDisk` and `WideTilt`.

## 6. Together

Let $L\le6.82843$. The five unused marks form one of the 1,221,759 sets. By `none_left` it avoids a group, which is impossible by section 3, or it is one of the four exceptions, and then $L\ge4+2\sqrt2$ by section 5. With section 1 this gives the theorem (`least`, `least_if_checked`, `squares_in_squares_40`). ∎

## 7. Remarks

- **Where geometry is needed.** All other cases closed in the search alone. Only the four sets of marks that are left need the theorem on ten tiles.
- **Uniqueness.** This proof shows that a packing of side $4+2\sqrt2$ belongs to one of the four cases, and so has centres in the ten boxes. That it is Göbel's packing is proved from there in [uniqueness/](uniqueness/README.md).
- **The size of the search.** 51,462 of the 54,235 groups close within 31 nodes of the search tree, all of them within 4,095.
