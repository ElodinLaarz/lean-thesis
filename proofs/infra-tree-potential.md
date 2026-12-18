# The potential lemma for height functions on a tree

## Statement

> **Lemma 1 (Recognizing a locus by internal degree).** Let $A$ be a nonempty convex subset of a tree $T$ in which every vertex has $a(t)$ neighbors in $A$, where $t \in \{\mathsf{V}, \mathsf{E}, \mathsf{L}\}$. Then $A$ is a locus of type $t$. Moreover, any walk $(z_i)_{i \in \mathbb{Z}}$ in $A$ with $z_i \sim z_{i+1}$ and $z_{i+2} \neq z_i$ is injective and, when $t = \mathsf{L}$, exhausts $A$.

> **Theorem 2 (The potential lemma).** Let $h \colon V(T) \to \mathbb{Z}$, $w \in \mathbb{Z}$, and $t \in \{\mathsf{V}, \mathsf{E}, \mathsf{L}\}$. Assume:
> * **(a)** $h(v) \le w$ for every vertex $v$;
> * **(b)** whenever $h(v) < w$, $v$ has a unique neighbor $u$ with $h(u) = h(v) + 1$, and every other neighbor $u'$ satisfies $h(u') = h(v) - 1$;
> * **(c)** whenever $h(v) = w$, $v$ has $a(t)$ neighbors $u$ with $h(u) = w$, and every other neighbor $u'$ satisfies $h(u') = w - 1$.
>
> Then $A := \{v : h(v) = w\}$ is a locus of type $t$, and $h(v) = w - d(v, A)$ for every $v$.

## Role in the development

Theorem 2 bridges purely local edge behavior on a tree to global distance from the top-level locus $A$. In [thm-tree-dictionary.md](thm-tree-dictionary.md), applying Theorem 2 to the matrix height $h_\tau$ immediately identifies its top locus $A_\tau$ and proves that optimal embeddings ($h_\tau(v) = 0$) are precisely the vertices at distance $w$ from $A_\tau$.

## Proof

### Proof of Lemma 1

First note that any walk $(x_i)$ (indexed by $\mathbb{N}$ or $\mathbb{Z}$) with $x_i \sim x_{i+1}$ and $x_{i+2} \neq x_i$ satisfies $d(x_i, x_j) = |i - j|$: inducting on $k$, the parity relation puts $d(x_m, x_{m+k+2}) \in \{k, k + 2\}$, and the value $k$ would make both $x_{m+k}$ and $x_{m+k+2}$ the neighbor of $x_{m+k+1}$ toward $x_m$, contradicting [infra-tree.md](infra-tree.md) (Lemma 1(a)). In particular, $(x_i)$ is injective. If every vertex of a convex set $A$ has degree $2$ in $A$ and $(z_i)_{i \in \mathbb{Z}}$ is such a walk in $A$, inducting on $d(z_i, c)$ shows $c \in \{z_j\}$ for every $c \in A$, because the neighbor of $z_i$ toward $c$ lies in $A$ and must be $z_{i-1}$ or $z_{i+1}$.

Now classify $A$ by $a(t)$. If $a(t) = 0$, fix $a \in A$; any other $c \in A$ would place the neighbor of $a$ toward $c$ in $A$, so $A = \{a\}$. If $a(t) = 1$, pick $a \in A$ and its unique neighbor $b \in A$; convexity forces every $c \in A \setminus \{a\}$ to satisfy $d(b, c) + 1 = d(a, c)$ and every $c \in A \setminus \{b\}$ to satisfy $d(a, c) + 1 = d(b, c)$, leaving $A = \{a, b\}$. If $a(t) = 2$, start from $a \in A$ with its two distinct neighbors $b, b' \in A$ and extend inductively in both directions by choosing at each step the unique neighbor in $A$ distinct from the previous vertex; splicing the two rays gives a non-backtracking walk $(z_i)_{i \in \mathbb{Z}}$ in $A$, which is injective and exhausts $A$ by the first paragraph. $\blacksquare$

### Proof of Theorem 2

By (a)-(c), every edge raises $h$ by at most $1$, so $h(u) \le h(v) + d(v, u)$ along any shortest path, giving $d(v, A) \ge w - h(v)$ whenever $A$ is reached. Conversely, iterating the upward step in (b) $w - h(v)$ times from any $v$ reaches a vertex of height $w$, proving both $A \neq \emptyset$ and $d(v, A) = w - h(v)$.

To verify convexity of $A$, suppose a shortest path between two vertices of $A$ leaves $A$. At its first vertex below height $w$, the unique neighbor of higher height by (b) is the vertex just visited; because a shortest path cannot backtrack, the next step lowers $h$ by $1$, and repeating this argument forces $h$ to decrease strictly along the rest of the path, so it can never return to $A$. Thus $A$ is convex, and (c) with Lemma 1 identifies $A$ as a locus of type $t$. $\blacksquare$

## Appendix: Lean correspondence

Declarations under `ForMathlib/` are in namespace `SimpleGraph`; those under `QuadraticOrder/Extensions/Tree/` are in namespace `QuadraticOrder`. Paths are relative to `singular_moduli/`.

| Statement | Lean declaration | File | Status |
|---|---|---|---|
| Lemma 1: non-backtracking walks | `SimpleGraph.IsTree.dist_add_eq_of_adj_of_ne`, `dist_eq_natAbs_of_adj_of_ne`, `injective_of_adj_of_ne` | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean` | proved |
| Lemma 1: filling a line & recognizing a locus | `QuadraticOrder.range_eq_of_isConvex_of_ncard_eq_two`, `IsLocus.range_eq_of_line`, `exists_int_seq_of_forall_exists_adj_ne`, `isLocus_of_isConvex_of_ncard_neighborSet_inter` | `QuadraticOrder/Extensions/Tree/LocusCriterion.lean` | proved |
| Theorem 2: potential lemma | `QuadraticOrder.le_add_one_of_adj_of_ascent`, `le_add_dist_of_forall_adj_le`, `exists_eq_and_dist_le_of_ascent`, `eq_sub_distTo_of_ascent`, `isConvex_setOf_eq_of_ascent`, `isLocus_setOf_eq_and_eq_sub_distTo` | `QuadraticOrder/Extensions/Tree/Potential.lean` | proved |

## References

- J.-P. Serre, *Trees*, Springer 1980, Chapter I, §2.
- [infra-tree.md](infra-tree.md), [thm-tree-count.md](thm-tree-count.md), [thm-tree-dictionary.md](thm-tree-dictionary.md).
