# The painted $6\times6\times6$ cube

There are **30,759,257,448** visible all-red crack patterns when the six faces of the cube have fixed positions. Interchanging indistinguishable bricks preserves the pattern. Allen O’Hara posed the problem in 2018 and explicitly allowed counting rotations separately. [Original question and comments](https://mathoverflow.net/questions/311875/a-spatial-orientation-counting-problem)

## What a crack pattern determines

In the original stack every brick exposes one $1\times2$ end face. The total area of red paint is $216$, exactly the area of the cube. An all-red reassembly therefore exposes every painted face. Its surface cracks reveal the $1\times2$ end of each brick. Extruding each such rectangle three units inward recovers all 36 placements.

This also justifies using a unit grid if the pieces can initially be rotated through arbitrary angles. On each square outer face the exposed rectangles tile the square. Their adjacency graph across positive-length segments is connected, as a path between two interior points can avoid all vertices and cross edges transversely. Sharing a segment aligns the two rectangles’ edge directions. A rectangle at the boundary then aligns the whole tiling with the square. Each brick exposes an end, so all its edges follow coordinate axes. A generic axis-parallel line through an interior point of a brick face reaches it from the cube wall after crossing bricks of integer widths. All brick face positions are therefore integers.

## The paint inventory

Write $L,M,S$ for the brick directions of lengths $3,2,1$. Classify the bricks by the normals of their painted faces. The original array gives the following stock.

| Painted normal directions | Quantity |
| --- | ---: |
| $L$ | 8 |
| $L,M$ | 16 |
| $L,S$ | 4 |
| $L,M,S$, positive hand | 4 |
| $L,M,S$, negative hand | 4 |

For a corner brick the ordered outward normals form a frame. Proper rotations preserve its handedness. At the eight original corners, moving to an adjacent corner changes one normal sign, giving four frames of each hand. For a brick with fewer painted directions, a sign on an unpainted axis may be chosen freely to realize a proper rotation.

A tiling with every end exposed needs only two stock tests. If $W,T$ count the bricks also exposing an $M$-normal or $S$-normal face, the exposed areas satisfy $72+3W+6T=216$. Requiring $T=12$ gives $W=24$. Exactly eight bricks occupy cube corners, and these are precisely the bricks counted by both $W$ and $T$. The original multiplicities now follow by requiring four positive-handed corners.

## The exact count

Cut at the three midplanes and reflect every octant into the same $3\times3\times3$ coordinates, with its outer corner at the origin. An end-exposed brick occupies all three positions on its $L$-axis within one octant. Its $S$-coordinate is a single $j\in\{0,1,2\}$. Only the $M$-axis can cross a midplane. A local fragment therefore has an ordered choice of axes, a medium start $i\in\{0,1,2\}$, and a short position $j$. Starts $0,1$ give whole bricks. Start $2$ gives a half-brick and requests an identical rod in the neighboring octant. Two octants match when their sets of requested rods agree, including each rod’s direction and position.

Enumerate exact covers of the 27 cells using these 54 fragments. At every stage choose an uncovered cell and branch on the viable fragments containing it. Each completed tiling follows a unique branch. There are 378 covers. For each, record its three rod sets and its doubled short-face score $d$. Each fragment with $j=0$ contributes two for a whole brick or one for a half. Also record the hand $h\in\{0,1\}$ of the unique corner brick. Choose the all-low corner with an even permutation of the axes as the reference for hand 1. This labels the two proper-rotation classes without fixing a determinant convention for the outward normals. Reflection across one axis complements $h$. The local counts provide a short verification table.

| $d$ | $h=0$ | $h=1$ |
| ---: | ---: | ---: |
| 2 | 18 | 18 |
| 3 | 63 | 63 |
| 4 | 63 | 63 |
| 5 | 45 | 45 |

Use $s=d-2$, so the desired total doubled score $24$ becomes total $s=8$. Form ordered $x$-adjacent pairs with equal $x$-rod sets. Record their remaining seam labels and grades $(s_0+s_1,h_0+1-h_1)$. Join two such pairs across $y$ when both $y$-seams agree, replacing the second pair’s hand score $k$ by $2-k$. Let $A(B,s,h)$ be the resulting number of four-octant slabs with ordered four-face $z$-boundary $B$ and grades $(s,h)$. Its opposite slab has the same boundary and contributes $4-h'$ to the global hand score if its stored hand is $h'$. The required global hand score is four exactly when $h=h'$. The desired count is consequently

$$
\sum_B\sum_{s=0}^8\sum_{h=0}^4 A(B,s,h)A(B,8-s,h)
=30\,759\,257\,448 .
$$

Every matching family glues uniquely because each crossing half comes with a unique identical partner in its neighboring octant. Every permissible tiling restricts to one such family.

## Independent computations

The Lean computation stores graded multiplicities as base-$2^{70}$ digits with exponent $9s+h$. There are at most eight hand units, so distinct valid grades have distinct exponents. There are at most $378^8<2^{70}$ octant assignments, so no grade can carry into another. The desired digit is 76. The proof checks that the stored sparse operations compute exactly the sum over assignments satisfying the twelve seams and two inventories.

The companion [Python check](verification/cube.py) uses coordinate sets for footprints, explicit sets of oriented rods on seams, and ordinary integer counts indexed by $(s,h)$. It obtains 2,214 occupied two-octant boundary keys and 9,121 four-octant boundary keys after dropping grades $s>8$, and reproduces the same answer. A separate [six-by-six-by-three half-cube search](verification/HalfCubeCheck.cs) imposes all five stock counts directly. It groups 17,096,702 half-cube arrangements into 56,409 states by inventory and central crossing mask. Pairing compatible halves gives the same total. The general exact-cover search method has a published treatment. [Donald Knuth, *Dancing Links*](https://arxiv.org/abs/cs/0011047)
