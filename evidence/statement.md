# Does the Lean statement say what the paper claims?

Two GPT 6.3 Astra sessions read `lean/Challenge.lean` on 27 December 2026.

- **First reader.** It saw only the Lean file, with the names replaced by neutral ones, and wrote down in plain words what
  the theorem says. Its text is below without changes. The names there: `spreadConst` is `bigLambda`, `BTree` is `WTree`,
  `labels` is `points`, `weight` is `span`, `Admissible` is `ConvexDeadline`.
- **Second reader.** It compared the Lean file, the text of the first reader and the 2024 paper by Bonichon, Casteigts,
  Gavoille and Hanusse. Its verdict was PASS. It answered in Russian; the table is a shortened translation, and its
  quotations from the paper are left out.

Neither reader judged whether the theorem is true. That is the job of Lean.

## Second reader

| Part of the statement | Finding |
|---|---|
| Space | Every normed plane and nothing else. Other dimensions are excluded |
| `bigLambda` | The same formula as in the paper. The set is not empty and is bounded by 4, so the supremum is a normal one |
| `WTree` | A wake-up tree of the paper. The awake robot is the starting point 0, and each node has at most two successors |
| `span` | The length of the longest branch, with the first trip included |
| `points` and `Perm` | Each sleeping robot is one node. Several robots at one point are allowed |
| Quantifiers | The tree may depend on the whole placement |
| `frontier` | The boundary of the convex hull of the sleeping robots. Points inside a side count, and so do all points of a hull that is a segment or a point. Points strictly inside are excluded |
| `IsLeast` | 1 + Λ is a deadline for every number of robots, and every other such deadline is at least as large |

The first reader's text differs from the paper in one word only: its root is the first sleeping robot, and the root in the
paper is the robot that is awake.

What a reader of the paper should know, according to the second reader:

- this is a restricted version of Conjecture 6 of the paper, not the conjecture itself;
- convex position here means that every robot is on the boundary of the hull, not that it is a corner;
- `IsLeast` says that no smaller deadline works, and does not say by itself that one placement needs the full time. The
  four robots of the lower bound do.

## First reader

### 1. Setup

Let $V$ be a type equipped with a normed additive commutative group structure (`NormedAddCommGroup V`) and a real normed vector space structure (`NormedSpace ℝ V`).

The hypothesis `hdim` is that

$$
\dim_{\mathbb R}V=2.
$$

No particular choice of norm is imposed.

### 2. Definitions

#### `spreadConst`

Define

$$
S(V)=\sup\left\{
\|u+v\|+\|u-v\|:
u,v\in V,\ \|u\|\le1,\ \|v\|\le1
\right\}.
$$

Both vectors range independently over the closed unit ball.

#### `BTree`

A `BTree V` is a finite ordered binary tree, recursively constructed as either:

- `nil`, the empty tree;
- `node p l r`, a node labelled by $p\in V$, with left subtree $l$ and right subtree $r$.

Either or both subtrees may be empty.

#### `BTree.labels`

The label list $L(T)$ is given by

$$
L(\mathrm{nil})=[],
$$

$$
L(\mathrm{node}(p,l,r))=[p]\mathbin{+\!\!+}L(l)\mathbin{+\!\!+}L(r),
$$

where $+\!\!+$ denotes list concatenation. Thus labels are listed in preorder, retaining every occurrence.

#### `BTree.weight`

For a starting point $x\in V$, define

$$
W(x,\mathrm{nil})=0,
$$

$$
W(x,\mathrm{node}(p,l,r))
=\|p-x\|+\max\{W(p,l),W(p,r)\}.
$$

Equivalently, for a nonempty tree this is the greatest total length of a root-to-leaf path, including an initial step from $x$ to the root, with each step measured by the norm.

As a process, one can interpret this as first travelling from $x$ to $p$ at unit speed, then starting the two subtree processes concurrently from $p$. Completion requires both to finish. An empty subtree requires no time.

The definitions specify this recursive cost and branching structure, not physical participants, their identities, actual trajectories, or rules concerning encounters with other positions during travel. They do not assert that every conceivable physical process has such a tree representation.

#### `Admissible`

A real number $B$ is admissible for $V$ if, for every natural number $n$ and every indexed family $p_0,\ldots,p_{n-1}\in V$ satisfying

1. $\|p_i\|\le1$ for every $i$;
2. $p_i\in\partial H$ for every $i$, where
   
$$
H=\operatorname{conv}_{\mathbb R}\{p_i:0\le i<n\},
$$

there exists a tree $T$ whose label list is a permutation of $[p_0,\ldots,p_{n-1}]$ and whose weight $W(0,T)$ is at most $B$.

Here $\partial H$ is the topological frontier in the ambient space $V$.

### 3. Final proposition

For every $V$ with the structures above, assuming $\dim_{\mathbb R}V=2$, let

$$
C=1+S(V).
$$

The theorem asserts both of the following:

1. **Membership.** For every $n\in\mathbb N$ and every $p:\mathrm{Fin}(n)\to V$, if every $p_i$ has norm at most $1$, and every $p_i$ belongs to the frontier of the convex hull of the range of $p$, then there exists a binary tree $T$ such that
   
$$
L(T)\text{ is a permutation of }[p_0,\ldots,p_{n-1}]
   \quad\text{and}\quad W(0,T)\le C.
$$

2. **Minimality.** For every $B\in\mathbb R$, if for every $n\in\mathbb N$ and every $p:\mathrm{Fin}(n)\to V$ satisfying those same two conditions there exists a binary tree $T$ with the required label permutation and $W(0,T)\le B$, then
   
$$
C\le B.
$$

The second assertion does not require any single family to attain the bound $C$.

### 4. Lean conventions and degenerate cases

- **`sSup`:** For real numbers, Lean assigns supremum $0$ to the empty set and to sets unbounded above. Neither convention is needed here: $u=v=0$ gives $0$, and the triangle inequality bounds every candidate by $4$. Thus $S(V)$ is finite.
- **`List.Perm`:** Order may change, but multiplicities must agree exactly. Equal positions remain separate label occurrences, although the convex hull uses the range as a set.
- **$n=0$:** Both position conditions are vacuous. Only the empty tree matches, with weight $0$.
- **$n=1$:** The singleton hull has empty ambient interior. Its point satisfies the frontier condition. The matching tree has one node and weight $\|p_0\|$.
- **All positions equal:** For $n>0$, their common point $p$ lies on the frontier. Every matching tree has weight $\|p\|$, since all subsequent steps have length zero.
- **Collinear positions:** Their hull has empty interior in $V$, so every position belongs to its frontier, including points strictly between the endpoints.
- **Full-dimensional hull:** The frontier consists of the polygon's boundary, including vertices and points in the relative interior of any edge. Strictly interior positions are excluded.
- **Negative $B$:** Such values are allowed in the quantifier but cannot be admissible, already because $n=0$ requires $0\le B$.
