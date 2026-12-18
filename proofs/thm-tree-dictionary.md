# Dictionary between optimal embeddings and distances in $T_p$

## Statement

Throughout, divisibility is in $\mathbb{Z}_p$, $\operatorname{adj}(g)$ denotes the adjugate, a matrix over $\mathbb{Z}_p$ is *unimodular* if its determinant is a unit, and $\tilde a \in \{0, \dots, p^n - 1\}$ denotes the canonical integer lift of $a \in \mathbb{Z}/p^n\mathbb{Z}$.

> **Definition 1 (Optimal embeddings, bases, forms, and height).** Let $p$ be a prime.
> 1. A matrix $\tau \in M_2(\mathbb{Z}_p)$ is *optimally embedded at* $v \in T_p$ if $\tau L(v) \subseteq L(v)$ and no $s \in \mathbb{Z}_p$ satisfies $(\tau - s)L(v) \subseteq p L(v)$ (equivalently, $\operatorname{End}(L(v)) \cap \mathbb{Q}_p[\tau] = \mathbb{Z}_p[\tau]$ for nonscalar $\tau$). Write $\operatorname{disc}\tau := (\operatorname{tr}\tau)^2 - 4\det\tau$. An element $x \in \mathbb{Z}_p$ is a *discriminant at $p$* if $p$ is odd, or $p = 2$ and $x \equiv 0, 1 \pmod 4$; it is *fundamental at $p$ of type* $\mathsf{V}$, $\mathsf{L}$, or $\mathsf{E}$ if, for odd $p$, it is a nonsquare unit, a square unit, or has valuation $1$, and for $p = 2$, $x \equiv 5 \pmod 8$, $x \equiv 1 \pmod 8$, or $x \equiv 8, 12 \pmod{16}$.
> 2. To $v \in V_n$, attach the basis matrix
> $$g_v := \begin{pmatrix} \tilde a & p^n \\ 1 & 0 \end{pmatrix} \quad (v = \mathrm{fin}_n(a)), \qquad g_v := \begin{pmatrix} 1 & 0 \\ p\tilde b & p^n \end{pmatrix} \quad (v = \mathrm{inf}_n(b)).$$
> Each *direction* $P \in \mathbb{P}^1(\mathbb{F}_p) = \mathbb{F}_p \cup \{\infty\}$ carries the transition matrix $E_\xi := \bigl(\begin{smallmatrix} 1 & 0 \\ \tilde\xi & p \end{smallmatrix}\bigr)$ ($\xi \in \mathbb{F}_p$) or $E_\infty := \bigl(\begin{smallmatrix} p & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$, and the neighbor $\nu_P(v)$ defined by $\nu_\xi(\mathrm{fin}_n(a)) = \mathrm{fin}_{n+1}(\tilde a + p^n\tilde\xi)$, $\nu_\xi(\mathrm{inf}_n(b)) = \mathrm{inf}_{n+1}(\tilde b + p^{n-1}\tilde\xi)$, $\nu_\infty(v) = \pi(v)$ ($v \neq r$), and $\nu_\infty(r) = \mathrm{inf}_1(0)$.
> 3. The *form* of $N \in M_2(\mathbb{Z}_p)$ is $q_N(x, y) := \det(z \mid Nz) = Ax^2 + Bxy + Cy^2$ ($z = (x, y)$), with $(A, B, C) = (N_{10},\, N_{11} - N_{00},\, -N_{01})$. A matrix $N$ is *scalar modulo $p^k$* if $p^k \mid A, B, C$; for nonscalar $N$, its *content* $\operatorname{cont}(N)$ is the largest such $k$. For nonscalar $\tau$ and $v \in T_p$, set $N_v := \operatorname{adj}(g_v)\tau g_v$, define the *height* $h_\tau(v) := \operatorname{cont}(N_v) - \ell(v)$, and write $(A, B, C)$ for the *primitive form* satisfying $q_{N_v} = p^{\operatorname{cont}(N_v)}(A, B, C)$.
> 4. For a form $(A, B, C)$ with $f(x) := A + Bx + Cx^2$ and a direction $P$, set $(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P) := (f(\tilde\xi), f'(\tilde\xi), C)$ for $P = \xi$ and $(C, B, A)$ for $P = \infty$. Call $P$ a *root* modulo $p$ if $p \mid \mathrm{val}_P$, and a *double root* if also $p \mid \mathrm{der}_P$.

> **Lemma 2 (Bases, change of basis, and the step formula).** Let $v \in T_p$ and let $\tau \in M_2(\mathbb{Z}_p)$ be nonscalar.
> 1. $L(v) = g_v\mathbb{Z}_p^2$ with $\det g_v = \pm p^{\ell(v)}$, and $P \mapsto \nu_P(v)$ bijects $\mathbb{P}^1(\mathbb{F}_p)$ onto the neighbors of $v$. For each direction $P$, there exist $e \in \{0, 1\}$ and a unimodular $U$ with $g_v E_P = p^e g_{\nu_P(v)} U$ and $\ell(\nu_P(v)) + 2e = \ell(v) + 1$. For any unimodular $k$, there exist a direction $P$ and unimodular $k'$ with $k E_\infty = E_P k'$.
> 2. For any $g \in M_2(\mathbb{Z}_p)$, $q_{\operatorname{adj}(g)Ng} = q_N \circ g$ and $\operatorname{disc}(\operatorname{adj}(g)Ng) = (\det g)^2 \operatorname{disc} N$. Whenever $B = p^e g_v k$ with $k$ unimodular, $h_\tau(v) = \operatorname{cont}(\operatorname{adj}(B)\tau B) - (\ell(v) + 2e)$. The primitive form $(A, B, C)$ of $\tau$ at $v$ has discriminant $\Delta_v = B^2 - 4AC$ satisfying $p^{2\operatorname{cont}(N_v)} \Delta_v = p^{2\ell(v)} \operatorname{disc}\tau$. For every direction $P$, $\mathrm{der}_P^2 - 4\,\mathrm{val}_P\,\mathrm{thd}_P = \Delta_v$, and $(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P)$ is primitive.
> 3. *Step formula:* writing $(A, B, C)$ for the primitive form of $\tau$ at $v$, set $e_P := 0$ if $p \nmid \mathrm{val}_P$, $e_P := 2$ if $p^2 \mid \mathrm{val}_P$ and $p \mid \mathrm{der}_P$, and $e_P := 1$ otherwise. Then
> $$h_\tau\bigl(\nu_P(v)\bigr) = h_\tau(v) + e_P - 1.$$

> **Lemma 3 (Roots of a primitive form).** Let $(A, B, C)$ be a primitive form over $\mathbb{Z}_p$ with discriminant $\Delta = B^2 - 4AC$.
> 1. $\Delta$ is a discriminant at $p$, and no fundamental $D$ equals $p^2 x$ for a discriminant $x$ at $p$.
> 2. A root modulo $p$ is double if and only if $p \mid \Delta$, in which case a root exists and is unique.
> 3. A direction $P$ satisfies $p^2 \mid \mathrm{val}_P$ and $p \mid \mathrm{der}_P$ if and only if $P$ is a root and $\Delta = p^2 x$ for a discriminant $x$ at $p$.
> 4. When $\Delta$ is fundamental at $p$ of type $\mathsf{V}$, $\mathsf{E}$, or $\mathsf{L}$, the form has $0$, $1$, or $2$ roots modulo $p$, respectively.

> **Theorem 4 (The locus of a matrix).** Let $\tau \in M_2(\mathbb{Z}_p)$ have discriminant $p^{2w} D$ with $D$ fundamental at $p$ of type $t$, and set $A_\tau := \{v \in T_p : h_\tau(v) = w\}$. Then:
> 1. $A_\tau$ is a locus of type $t$ in $T_p$, and $h_\tau(v) = w - d(v, A_\tau)$ for every $v \in T_p$;
> 2. $\tau$ is optimally embedded at $v$ if and only if $h_\tau(v) = 0$, equivalently $d(v, A_\tau) = w$ (whereas a scalar matrix is optimal at no vertex).

> **Proposition 5 (The resultant key identity).** For two binary forms $q_1 = (A_1, B_1, C_1)$ and $q_2 = (A_2, B_2, C_2)$, define their *resultant* $R(q_1, q_2) := (A_1 C_2 - A_2 C_1)^2 - (A_1 B_2 - A_2 B_1)(B_1 C_2 - B_2 C_1)$. Let $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ be nonscalar with $m := \det(\tau_1\tau_2 - \tau_2\tau_1) \neq 0$. At any vertex $v \in T_p$ with primitive forms $Q_1, Q_2$ of $\tau_1, \tau_2$:
> 1. $R(Q_1, Q_2) \neq 0$ and
> $$v_p(m) = 2\bigl(h_{\tau_1}(v) + h_{\tau_2}(v)\bigr) + v_p\bigl(R(Q_1, Q_2)\bigr).$$
> 2. For any direction $P$: if $P$ is a common root of $Q_1, Q_2$, then $p \mid R(Q_1, Q_2)$ (and $p^2 \mid R(Q_1, Q_2)$ if $P$ is double for both); if $P$ is a double root of $Q_2$ and $p \mid R(Q_1, Q_2)$, then $P$ is a root of $Q_1$.
> 3. If $\operatorname{disc}(Q_1)$ is fundamental of type $\mathsf{V}$ and $Q_2$ has a root, then $p \nmid R(Q_1, Q_2)$; if $\operatorname{disc}(Q_1)$ is fundamental of type $\mathsf{E}$ and $p \mid R(Q_1, Q_2)$, then the unique double root of $Q_1$ is also a root of $Q_2$.

> **Proposition 6 (Relative position of two loci).** Let $\tau_i \in M_2(\mathbb{Z}_p)$ ($i = 1, 2$) have discriminant $p^{2w_i} D_i$ with $D_i$ fundamental at $p$ of type $t_i$, let $A_i = \{v : h_{\tau_i}(v) = w_i\}$ be their loci, and assume $m := \det(\tau_1\tau_2 - \tau_2\tau_1) \neq 0$. Put $\mu := v_p(m)$ and $n := \mu - 2(w_1 + w_2)$. Then $A_1$ and $A_2$ stand in the position prescribed by $\mu$ ([q-3-0-1.md](q-3-0-1.md), Definition 1).

> **Theorem 7 (The tree dictionary and common optimal count).** Let $p$ be a prime and let $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ have discriminants $p^{2w_i} D_i$ ($D_i$ fundamental at $p$ of type $t_i$) with $m := \det(\tau_1\tau_2 - \tau_2\tau_1) \neq 0$. Then
> $$\#\{v \in T_p : \tau_1 \text{ and } \tau_2 \text{ are optimally embedded at } v\} = N^{\mathrm{cl}}_p\bigl(t_1, w_1;\, t_2, w_2;\, v_p(m)\bigr).$$
> In particular, defining $x(\tau_1, \tau_2) := 2\operatorname{tr}(\tau_1\tau_2) - \operatorname{tr}\tau_1\operatorname{tr}\tau_2$, we have
> $$4\det(\tau_1\tau_2 - \tau_2\tau_1) = \operatorname{disc}\tau_1\,\operatorname{disc}\tau_2 - x(\tau_1, \tau_2)^2.$$
> Hence if integers $d_1, d_2, x, m$ satisfy $4m = d_1 d_2 - x^2$ with $m \neq 0$ and $d_i = p^{2w_i} D_i$ ($D_i$ of type $t_i$ at $p$), and $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ have $\operatorname{disc}\tau_i = d_i$ and $x(\tau_1, \tau_2) = x$, then $\det(\tau_1\tau_2 - \tau_2\tau_1) = m$ and their common optimal vertices in $T_p$ number $N^{\mathrm{cl}}_p(t_1, w_1;\, t_2, w_2;\, v_p(m))$.

## Role in the development

Theorem 7 connects the arithmetic problem of counting simultaneous optimal embeddings of two quadratic orders into maximal orders of $M_2(\mathbb{Q}_p)$ to the abstract tree count of [thm-tree-count.md](thm-tree-count.md). Together with the local existence theorem in [thm-local-pair.md](thm-local-pair.md), it proves that the local factor $N_p(m)$ of [q-3-0-1.md](q-3-0-1.md) counts common optimal vertices at every prime $p \neq \ell$.

## Proof

### Proof of Lemma 2

In (1), evaluating $g_v(u_0, u_1)$ recovers the defining congruences of $L(v)$, and [infra-lattice-tree.md](infra-lattice-tree.md) (Proposition 2(1)) verifies that $\nu_P(v)$ exhausts the $p + 1$ neighbors of $v$. Multiplication gives $g_v E_\xi = g_{\nu_\xi(v)}$ ($e = 0, U = I$), $g_r E_\infty = g_{\mathrm{inf}_1(0)}\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)$, and (for $v \neq r$, factoring $g_v = g_{\pi(v)}E_\xi$ via the last base-$p$ digit $\xi$ of $v$) $g_v E_\infty = p\,g_{\pi(v)}\bigl(\begin{smallmatrix}1&0\\\xi&1\end{smallmatrix}\bigr)$ ($e = 1$). For unimodular $k = \bigl(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\bigr)$, take $P = \infty$ when $p \mid b$ or $\xi \equiv d/b \pmod p$ when $p \nmid b$ to factor $k E_\infty = E_P k'$ with $k'$ unimodular.

Part (2) follows by direct polynomial expansion, using $g_v N_v \operatorname{adj}(g_v) = p^{2\ell(v)}\tau$ (so $N_v$ is nonscalar), $\operatorname{adj}(B)\tau B = p^{2e}\operatorname{adj}(k)N_v k$, and the linear inversion recovering $(A, B, C)$ from $(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P)$.

For (3), set $k := \operatorname{cont}(N_v)$. By (2), $\operatorname{adj}(E_P) N_v E_P$ has form $p^k(\mathrm{val}_P,\, p\,\mathrm{der}_P,\, p^2\mathrm{thd}_P)$. Because $(\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P)$ is primitive, $p^2$ divides all three entries if and only if $p^2 \mid \mathrm{val}_P$ and $p \mid \mathrm{der}_P$, in which case $\mathrm{thd}_P$ is a unit so $p^3$ cannot divide the third entry. Hence $\operatorname{cont}(\operatorname{adj}(E_P)N_v E_P) = k + e_P$. Since $g_v E_P = p^e g_{\nu_P(v)} U$ with $\ell(\nu_P(v)) + 2e = \ell(v) + 1$ by (1), part (2) gives $h_\tau(\nu_P(v)) = (k + e_P) - (\ell(v) + 1) = h_\tau(v) + e_P - 1$. $\blacksquare$

### Proof of Lemma 3

Part (1) checks squares modulo $4$ and the definition of fundamental elements. For (2), $\mathrm{der}_P^2 \equiv \Delta \pmod p$ at any root $P$ characterizes double roots. If a double root $P$ coexisted with another root $Q$, expanding $\bar f$ at $P$ would kill $\bar A, \bar B, \bar C$, violating primitivity. When $p \mid \Delta$, either $p \mid C$ (giving $P = \infty$) or $p \nmid C$, where $\xi = -\bar B/(2\bar C)$ (odd $p$) or $\xi \in \{0, 1\}$ ($p = 2$, $2 \mid B$) gives a root.

For (3), if $\mathrm{der}_P = p\beta$ and $\mathrm{val}_P = p^2 c$, then $\Delta = p^2(\beta^2 - 4c\,\mathrm{thd}_P)$. Conversely, if $\Delta = p^2 x$ and $P$ is a root, (2) makes $P$ double, so $\mathrm{thd}_P \in \mathbb{Z}_p^\times$; for odd $p$ this forces $p^2 \mid \mathrm{val}_P$, and for $p = 2$ writing $\mathrm{der}_P = 2\beta$ gives $\mathrm{val}_P\,\mathrm{thd}_P = \beta^2 - x \equiv 0, 1, 3 \pmod 4$ and even, hence divisible by $4$.

For (4), any root in type $\mathsf{V}$ would make $\Delta$ a square modulo $p$ (odd $p$) or $\equiv 1 \pmod 8$ ($p = 2$); type $\mathsf{E}$ follows from (2); and in type $\mathsf{L}$, quadratic completion (odd $p$) or inspecting $C, A, A + B + C \bmod 2$ ($p = 2$, $B$ odd, $8 \mid 4AC$) produces two distinct roots. $\blacksquare$

### Proof of Theorem 4

At any vertex $v$ with $h := h_\tau(v)$ and primitive form discriminant $\Delta$, Lemma 2(2) gives $p^{2h}\Delta = p^{2w} D$. Hence $h \le w$ by Lemma 3(1). When $h < w$, we have $\Delta = p^2 x$ for $x = p^{2(w-h-1)} D$, so Lemma 3(2)-(3) and the step formula (Lemma 2(3)) give a unique neighbor of height $h + 1$ and all other neighbors of height $h - 1$. When $h = w$, we have $\Delta = D$, so no neighbor reaches $w + 1$ and Lemma 3(4) gives $a(t)$ neighbors of height $w$ and the rest at $w - 1$. Applying the potential lemma ([infra-tree-potential.md](infra-tree-potential.md), Theorem 2) on $T_p$ proves (1).

For (2), a scalar matrix $\tau = cI$ fails optimality at $s = c$. For nonscalar $\tau$ and $v$ of level $n$, put $\det g_v = \lambda p^n$ ($\lambda = \pm 1$). Multiplying $\sigma g_v = c g_v M$ by $\operatorname{adj}(g_v)$ shows $\sigma L(v) \subseteq c L(v) \iff c p^n \mid \operatorname{adj}(g_v)\sigma g_v$. Thus $\tau L(v) \subseteq L(v) \iff p^n \mid N_v$, and $(\tau - s)L(v) \subseteq p L(v) \iff p^{n+1} \mid N_v - s\lambda p^n I$. Because the first row of $\operatorname{adj}(g_v)$ is $(0, -p^n)$ or $(p^n, 0)$, $p^n$ always divides the first row of $N_v$: consequently, $N_v$ is scalar modulo $p^n$ if and only if $p^n \mid N_v$. Once $p^n \mid N_v$, writing $(N_v)_{00} = p^n c_0$ and taking $s = \lambda c_0$ shows that some $s$ satisfies $p^{n+1} \mid N_v - s\lambda p^n I$ if and only if $N_v$ is scalar modulo $p^{n+1}$. Therefore $\tau$ is optimal at $v$ if and only if $\operatorname{cont}(N_v) = n$, i.e., $h_\tau(v) = 0$. $\blacksquare$

### Proof of Proposition 5

Direct expansion verifies $\det(N_1 N_2 - N_2 N_1) = -R(q_{N_1}, q_{N_2})$, $R(\lambda q_1, \mu q_2) = \lambda^2 \mu^2 R(q_1, q_2)$, and $\det(N_1' N_2' - N_2' N_1') = (\det g)^4 \det(N_1 N_2 - N_2 N_1)$ for $N_i' = \operatorname{adj}(g) N_i g$. Applying these at $g = g_v$ (with $\det g_v = \pm p^{\ell(v)}$ and $q_{N_{i,v}} = p^{k_i} Q_i$) gives $m\,p^{4\ell(v)} = -p^{2(k_1 + k_2)} R(Q_1, Q_2)$; taking valuations and subtracting $4\ell(v)$ proves (1).

Moving any direction $P$ to $(1, 0)$ leaves $R(Q_1, Q_2) = R(Q_1^P, Q_2^P)$ invariant, where $Q_i^P = (\mathrm{val}_P, \mathrm{der}_P, \mathrm{thd}_P)$. Expanding
$$R(q_1, q_2) = A_1 q_1(C_2, -B_2) + A_2 K = (A_1 C_2)^2 + A_2 K + B_2 A_1(B_2 C_1 - B_1 C_2)$$
gives $p \mid R$ when $p \mid A_1, A_2$, $p^2 \mid R$ when $p \mid A_1, A_2, B_1, B_2$, and $R \equiv (A_1 C_2)^2 \pmod p$ when $p \mid A_2, B_2$ (with $C_2$ a unit by primitivity), proving (2). For (3), a form of fundamental type $\mathsf{V}$ has no roots modulo $p$ and hence takes unit values on every primitive vector $(x, y) \in \mathbb{Z}_p^2$, making $R \equiv \mathrm{val}_P(Q_1)\,Q_1^P(\mathrm{thd}_P(Q_2), -\mathrm{der}_P(Q_2)) \pmod p$ a unit at any root $P$ of $Q_2$; type $\mathsf{E}$ combines Lemma 3(2) with (2). $\blacksquare$

### Proof of Proposition 6

At any vertex $v \in A_i$ with primitive form $Q_i$, Lemma 2(3) and Theorem 4(1) show that $\nu_P(v) \in A_i$ if and only if $P$ is a root of $Q_i$, while at any vertex $v$ with $h_{\tau_i}(\nu_P(v)) = h_{\tau_i}(v) + 1$, $P$ is a double root of $Q_i$.

*Disjoint loci ($A_1 \cap A_2 = \emptyset$).* Choose closest vertices $a_i \in A_i$ at distance $\beta = d(a_1, a_2) \ge 1$, let $u = \nu_P(a_1)$ be the neighbor of $a_1$ toward $a_2$, and let $Q_1, Q_2$ be the primitive forms at $a_1$. Since $d(u, A_2) = \beta - 1$, we have $h_{\tau_2}(u) = h_{\tau_2}(a_1) + 1$, making $P$ a double root of $Q_2$; meanwhile $u \notin A_1$, so $P$ is not a root of $Q_1$. Proposition 5(2) forces $p \nmid R(Q_1, Q_2)$, and Proposition 5(1) at $a_1$ gives $\mu = 2(w_1 + w_2 - \beta)$, so $n = -2\beta < 0$ is even and $d(A_1, A_2) = -n/2$.

*Intersecting loci ($v \in A_1 \cap A_2$).* Proposition 5(1) at $v$ gives $n = v_p(R(Q_1, Q_2)) \ge 0$. If $n = 0$, any second vertex $v' \in A_1 \cap A_2$ would place the neighbor $\nu_P(v)$ toward $v'$ in both loci by convexity, making $P$ a common root and forcing $p \mid R(Q_1, Q_2)$ (Proposition 5(2)); thus $A_1 \cap A_2 = \{v\}$. If $n > 0$, Proposition 5(3) rules out $\mathsf{V}/\mathsf{E}$ and $\mathsf{V}/\mathsf{L}$, forces $A_1 \subseteq A_2$ whenever $t_1 = \mathsf{E}$, and (via (2)) forces $n \ge 2$ when $t_1 = t_2 = \mathsf{E}$.

*Two intersecting lines ($t_1 = t_2 = \mathsf{L}$, $v \in A_1 \cap A_2$).* At $v$ of level $\ell$, the primitive form of $N_1$ has fundamental discriminant $D_1$ of type $\mathsf{L}$, hence two simple roots modulo $p$ (Lemma 3(4)). Hensel's lemma lifts them to null vectors forming a unimodular $\kappa$ such that $M_1 = \operatorname{adj}(G)\tau_1 G$ (with $G := g_v \kappa$) has form $p^{\ell + w_1}(0, \beta, 0)$ ($\beta \in \mathbb{Z}_p^\times$). Write $p^{\ell + w_2}(A, B, C)$ for the form of $M_2 := \operatorname{adj}(G)\tau_2 G$. Since $R((0, \beta, 0), (A, B, C)) = -\beta^2 AC$, we get $(\det\kappa)^4 m = -p^{2(w_1 + w_2)}\beta^2 AC$, so $A, C \neq 0$ and $v_p(A) + v_p(C) = n$.

Put $S := \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ and $\Delta_j := \bigl(\begin{smallmatrix} p^j & 0 \\ 0 & 1 \end{smallmatrix}\bigr) = E_\infty^j$. Iterating Lemma 2(1) on $G\Delta_j$ and $GS\Delta_j$ produces two rays $r_j, r'_j$ starting at $v$ such that $G\Delta_j$ (resp. $GS\Delta_j$) is a basis at $r_j$ (resp. $r'_j$) of exponent $\ell + j$. Replacing $G$ by $G\Delta_j$ sends a form $p^c(A', B', C')$ to $p^c(p^{2j}A', p^j B', C')$, while $S$ swaps $A'$ and $C'$. Hence: (i) when $p \nmid B'^2 - 4A'C'$, the content increases by $\min(j, v_p(C'))$, giving $h(r_j) = c - \ell - \max(0, j - v_p(C'))$; (ii) for $(0, 0, C')$ the height is $c - \ell - j$; and (iii) for $(A', 0, 0)$ the height is $c - \ell + j$. By (i), both rays stay in $A_1$ ($C' = 0$). Splice them as $z_j = r_j$ ($j \ge 0$) and $z_{-j} = r'_j$ ($j \ge 0$). The test matrix $\sigma := G\bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)\operatorname{adj}(G)$ has form with only $C'$ nonzero in $G$-coordinates and only $A'$ nonzero in $GS$-coordinates, so (ii)-(iii) give $h_\sigma(z_j) = \ell - j$ for all $j \in \mathbb{Z}$. Thus $(z_j)$ is injective, whence $A_1 = \{z_j : j \in \mathbb{Z}\}$ by [infra-tree-potential.md](infra-tree-potential.md) (Lemma 1). Finally, (i) applied to $M_2$ shows $h_{\tau_2}(z_j) = w_2$ precisely for $-v_p(A) \le j \le v_p(C)$, giving $\#(A_1 \cap A_2) = v_p(A) + v_p(C) + 1 = n + 1$. $\blacksquare$

### Proof of Theorem 7

By Theorem 4, the common optimal vertices form $\{v \in T_p : d(v, A_1) = w_1,\ d(v, A_2) = w_2\}$, where $A_1, A_2$ stand in the position prescribed by $v_p(m)$ by Proposition 6. Since $T_p$ is $(p + 1)$-regular ([infra-lattice-tree.md](infra-lattice-tree.md)), [thm-tree-count.md](thm-tree-count.md) (Theorem 4) gives the count $N^{\mathrm{cl}}_p(t_1, w_1;\, t_2, w_2;\, v_p(m))$.

Setting $e_i := 2\tau_i - \operatorname{tr}\tau_i$, Cayley-Hamilton gives $e_i^2 = \operatorname{disc}\tau_i$, trace-zero matrices satisfy $e_1 e_2 + e_2 e_1 = \operatorname{tr}(e_1 e_2) = 2x(\tau_1, \tau_2)$, and expanding $-4R(q_{\tau_1}, q_{\tau_2}) = \operatorname{disc}\tau_1\,\operatorname{disc}\tau_2 - x(\tau_1, \tau_2)^2$ yields the determinant identity. Since divisibility of integers by $p^n$ agrees in $\mathbb{Z}$ and $\mathbb{Z}_p$, an integer $D_i$ of type $t_i$ at $p$ is fundamental at $p$ of type $t_i$ in $\mathbb{Z}_p$, giving the final assertion. $\blacksquare$

## Appendix: Lean correspondence

All declarations below are proved under `singular_moduli/QuadraticOrder/Extensions/LatticeTree/`: `Optimal.lean`, `Basis.lean`, `Height.lean`, `LocalStep.lean`, `OptimalHeight.lean`, `HeightLocus.lean`, `Resultant.lean`, `Position.lean`, `Diagonal.lean`, `LineLine.lean`, `Dictionary.lean`, `Invariants.lean`, and `Examples.lean`.

| Statement | Lean declarations | File |
|---|---|---|
| Definition 1: optimal embedding, bases, forms, height | `IsOptimalAt`, `matrixDisc`, `IsFundamentalAt`, `HasLocus`, `LatticeVertex.{basis,child,nbr}`, `dirMatrix`, `IsScalarMod`, `content`, `localMatrix`, `height`, `HasForm`, `dirVal`, `dirDer`, `dirThd`, `resVal`, `resDer`, `IsDiscAt` | `Optimal.lean`, `Basis.lean`, `Height.lean`, `LocalStep.lean` |
| Lemma 2: bases, change of basis, step formula | `LatticeVertex.{mem_lattice_iff,exists_det_basis,adj_nbr,nbr_injective,range_nbr,basis_mul_dirMatrix,exists_nbr_basis_eq}`, `exists_dirMatrix_mul_eq`, `conj_apply_*`, `IsScalarMod.conj`, `isScalarMod_conj_iff`, `isScalarMod_pow_smul`, `matrixDisc_conj`, `exists_not_isScalarMod_localMatrix`, `height_eq_of_basis`, `HasForm.{disc_localMatrix,isScalarMod_conj_dirMatrix}`, `dirDer_sq_sub`, `dvd_of_dvd_dir`, `height_nbr_*` | `Basis.lean`, `Height.lean` |
| Lemma 3: roots of a primitive form | `isDiscAt_disc`, `IsDiscAt.pow_mul`, `IsFundamentalAt.{isDiscAt,ne_sq_mul}`, `dvd_dirDer_of_dvd_disc`, `not_dvd_dirDer_of_not_dvd_disc`, `resVal_unique`, `eq_of_dvd_dirVal`, `exists_resVal_eq_zero`, `exists_dvd_dirVal`, `exists_disc_eq_of_sq_dvd`, `sq_dvd_dirVal`, `not_dvd_dirVal_of_vertex`, `exists_pair_resVal_*`, `ncard_setOf_dvd_dirVal` | `LocalStep.lean` |
| Theorem 4: locus of a matrix & optimality = height zero | `height_le`, `exists_adj_height_eq_add_one`, `exists_setOf_adj_height_eq`, `forall_exists_mulVec_eq_iff`, `LatticeVertex.forall_mem_lattice_iff`, `pow_level_dvd_localMatrix_zero`, `isOptimalAt_iff_height_eq_zero`, `not_isOptimalAt_smul_one`, `heightLocus`, `isLocus_heightLocus`, `height_eq_sub_distTo`, `height_eq_zero_iff_distTo_eq`, `hasLocus_heightLocus` | `LocalStep.lean`, `OptimalHeight.lean`, `HeightLocus.lean` |
| Proposition 5: resultant key identity | `formRes*`, `det_comm_*`, `conj_mul_conj`, `dvd_formRes*`, `sq_dvd_formRes*`, `dvd_dirVal_of_dvd_formRes`, `not_dvd_{eval,formRes}_of_vertex`, `IsFundamentalAt.dvd_of_edge`, `exists_dvd_dir*_of_*`, `valuation_det_comm*`, `pow_dvd_formRes_iff`, `HasForm.{dvd_dir_of_height_nbr,disc_eq_of_mem_heightLocus,nbr_mem_heightLocus_iff}`, `exists_forms_of_mem_inter` | `Resultant.lean`, `Position.lean` |
| Proposition 6: relative position & two lines | `position_of_disjoint`, `two_mul_le_valuation_of_mem_inter`, `inter_eq_singleton_of_valuation_eq`, `false_of_vertex_of_ne_vertex`, `heightLocus_subset_of_edge`, `add_two_le_valuation_of_edge_edge`, `IsLocus.{eq_singleton_of_mem,eq_pair_of_mem}`, `ncard_heightLocus_inter_of_line_line`, `inPosition_heightLocus` | `Position.lean`, `Diagonal.lean`, `LineLine.lean` |
| Theorem 7: tree dictionary & integer invariants | `ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition`, `inPosition_heightLocus_valuation`, `treeDictionary`, `ncard_setOf_isOptimalAt_eq_localFactor`, `pairInvariant*`, `two_smul_sub_trace_*`, `trace_sq_sub_four_mul_det`, `neg_four_mul_formRes`, `four_mul_det_comm*`, `natCast_dvd_intCast_iff`, `two_pow_dvd_intCast_sub_iff`, `valuation_intCast`, `IsFundamentalAtInt*`, `isFundamentalAt*_iff`, `det_comm_eq_intCast`, `ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant` | `Optimal.lean`, `Dictionary.lean`, `Invariants.lean` |

## References

- J.-P. Serre, *Trees*, Springer 1980, Chapter II, §1.
- [infra-lattice-tree.md](infra-lattice-tree.md), [infra-tree-potential.md](infra-tree-potential.md), [thm-tree-count.md](thm-tree-count.md).
