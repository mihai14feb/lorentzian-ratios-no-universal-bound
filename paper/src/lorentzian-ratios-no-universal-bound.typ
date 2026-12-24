#set document(title: "Normalized bounded ratios of Lorentzian matrices have no universal bound", author: "Constantin Mihai-Valentin", keywords: ("Lorentzian matrices", "bounded ratios", "cut cone", "hypercontractivity", "small-set expansion", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.3cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], $ #body $, [(#tag)])
#let stmt(name, body) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(body) = block(above: 0.8em, below: 1.1em)[_Proof._ #body #h(1fr) $square$]
#let Lor = $cal(L)_n^+$
#let ip(a, b) = $lr(chevron.l #a, #b chevron.r)$

#align(center)[
  #text(size: 15.5pt, weight: "bold")[Normalized bounded ratios of Lorentzian matrices \ have no universal bound]
  #v(0.3em)
  On a question of Huang, Huh, Soskin and Wang, arXiv:2510.25030
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 25 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/lorentzian-ratios-no-universal-bound")[github.com/mihai14feb/lorentzian-ratios-no-universal-bound]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* A Lorentzian matrix is a symmetric matrix with nonnegative entries and at most one positive eigenvalue. Huang, Huh, Soskin and Wang studied the monomials in the entries that are bounded on the Lorentzian matrices with positive entries and unit diagonal. They asked whether one constant bounds all these monomials after a natural normalization of the exponents. We show that there is no such constant. More precisely, for every $theta < 1$ and every sufficiently large $r$, some normalized monomial takes a value of at least $(log r)^theta$ at a matrix of rank $r$. The matrices and the exponents are explicit. They come from the discrete cube, and the main tool is the expansion of small sets under noise. The results are verified in Lean 4.

  *Keywords.* Lorentzian matrices, bounded ratios, cut cone, hypercontractivity, small-set expansion, formal verification in Lean 4.
]

= The question and the results

Let $Lor$ be the set of symmetric $n times n$ matrices with positive entries and at most one positive eigenvalue. For a real vector $alpha = (alpha_(i j))_(1 <= i < j <= n)$ and a matrix $P = (p_(i j))$ in $Lor$ with unit diagonal put
$ P^alpha = product_(i < j) p_(i j)^(alpha_(i j)), $
and let $f(alpha)$ be the supremum of $P^alpha$ over all these $P$. Following @hhsw, $alpha$ is a _reduced bounded ratio_ if $f(alpha) < infinity$, and it is _normalized_ if $sum_(i<j) alpha_(i j) = -1$. For $S subset.eq {1, ..., n}$ let $delta(S)_(i j)$ be $1$ if exactly one of $i, j$ is in $S$, and $0$ otherwise. Theorem B of @hhsw says that
#eq(1, $f(alpha) < infinity quad <==> quad sum_(i<j) alpha_(i j) delta(S)_(i j) <= 0 "for every" S.$)

Conjecture 1.10 of @hhsw says that $f(alpha) <= 2$ for every normalized reduced bounded ratio. This is true for $n <= 5$ @hhsw, and also if only matrices of rank at most two are allowed @vaseghi. It is false for $n = 7$, as was shown by Zhou @zhou and by Baldi and Kummer @bk. In footnote 3 of @hhsw the authors write that they do not know whether there is a universal constant $c$ with $f(alpha) <= c$ for all $n$ and all normalized reduced bounded ratios $alpha$. We show that there is none.

#stmt("Theorem 1")[Let $k = 2^j$ with an integer $j >= 0$, let $0 < epsilon <= 1\/2$ and $K = (1\/epsilon)^(4k+1)$, and let $m, N >= 1$ be integers. Put
$ V = (1 - epsilon) log(1+k) - log 2 - (1 - epsilon + K/2) k^2/N, quad quad D' = 1 + epsilon + K/(2m) + (1 - epsilon + K/2) 2^(-N). $
If $V >= 0$, then there are a normalized reduced bounded ratio $alpha$ and a matrix $P in Lor$, $n = m + 2^N$, with unit diagonal and rank $N + 1$, such that $log P^alpha >= V\/D'$.]

#stmt("Corollary 2")[For $k = 2^j$ put $K = 2^(4k+1)$, $N = K k^2$ and $n = K + 2^N$. If the right side is nonnegative, there are such $alpha$ and $P in Lor$, with $P$ of rank $N + 1$ and
$ log P^alpha >= 2/5 (1/2 log(1+k) - log 2 - 1). $
In particular, no constant bounds $f(alpha)$ for all $n$ and all normalized reduced bounded ratios $alpha$.]

#stmt("Theorem 3")[For every $theta < 1$ there is an $r_0$ such that for every $r >= r_0$ there are an $n$, a normalized reduced bounded ratio $alpha$ and a matrix $P in Lor$ with unit diagonal and rank $r$ with $P^alpha >= (log r)^theta$.]

The idea is as follows. We take many points on a sphere in hyperbolic space, placed like the vertices of a cube, together with several copies of the centre. The ratio compares pairs of independent vertices with pairs of vertices that differ in few coordinates. In the matrix, the entries of the first kind are about $k$ and those of the second kind are bounded on average. A small set of vertices, on the other hand, separates both kinds of pairs almost equally often, because noise leaves a small set with high probability. The cuts that are not small are controlled by the pairs that contain the centre.

= The matrix

Let $Q = {-1, 1}^N$ and $k >= 1$. On $RR^(1+N)$ we use the form $(s, u) dot (s', u') = s s' - ip(u, u')$. The indices of the matrix are $m$ copies of a _centre_, which all stand for the vector $o = (1, 0)$, and the points $y in Q$, which stand for the vectors $(sqrt(1+k), sqrt(k\/N) thin y)$. Let $P$ be the Gram matrix of these $n = m + 2^N$ vectors. We write $a, b$ for copies of the centre and $h(y, y')$ for the fraction of the coordinates in which $y$ and $y'$ differ. Since $ip(y, y') = N (1 - 2 h(y, y'))$, the entries of $P$ are
#eq(2, $p(a, b) = 1, quad p(a, y) = sqrt(1+k), quad p(y, y') = 1 + 2 k thin h(y, y').$)
They are positive, the diagonal entries are $1$, and $P$ has at most one positive eigenvalue because the form has only one positive square. So $P in Lor$.

#stmt("Lemma 4")[The rank of $P$ is $N + 1$.]
#proof[The form is nondegenerate, so the rank of $P$ is the dimension of the span of the vectors. If $y$ and $y'$ differ only in the coordinate $ell$, then the difference of their vectors is a nonzero multiple of the $ell$-th unit vector of $RR^N$. Together with $o$ these vectors span $RR^(1+N)$.]

= The ratio

Let $y, y'$ be independent uniform random points of $Q$, and let $y''$ arise from $y$ by changing the sign of each coordinate independently with probability $1\/(2k)$. Let $a, b$ be independent uniform random copies of the centre, independent of the points of $Q$. For a symmetric function $d$ on pairs of indices with $d(i, i) = 0$ put
#eq(3, $L(d) = (1 - epsilon) EE d(y, y') - EE d(y, y'') - EE d(a, b) - K (EE d(a, y) - 1/2 EE d(a, b) - 1/2 EE d(y, y')).$)
This is linear in $d$, so $L(d) = sum_(i<j) beta_(i j) d(i, j)$ with an explicit vector $beta$. We show that $L <= 0$ on all cuts, that $L$ is large at $d = log P$, and that $D = -sum_(i<j) beta_(i j)$ is positive and bounded. Then $alpha = beta \/ D$ is the ratio we want.

= Small sets

For $0 <= rho <= 1$ let $T_rho$ be the noise operator on functions on $Q$: $(T_rho F)(y)$ is the mean of $F(z)$, where $z$ arises from $y$ by changing each sign independently with probability $(1 - rho)\/2$. It is self-adjoint and $T_rho T_sigma = T_(rho sigma)$; see @odonnell. We write $ip(F, G) = EE F G$ and $norm(F)_p = (EE |F|^p)^(1\/p)$ for the uniform distribution on $Q$. The following inequality is due to Bonami @bonami.

#stmt("Lemma 5")[If $3 rho^2 <= 1$, then $norm(T_rho F)_4 <= norm(F)_2$ for every real function $F$ on $Q$.]
#proof[We use induction on $N$; for $N = 0$ there is nothing to prove. Write $F = G + x H$, where $x$ is the last coordinate and $G, H$ do not depend on it. Then $T_rho F = T_rho G + rho x thin T_rho H$. The odd powers of $x$ have mean zero, so by the Cauchy–Schwarz inequality and the induction hypothesis
$ EE (T_rho F)^4 &= EE (T_rho G)^4 + 6 rho^2 thin EE (T_rho G)^2 (T_rho H)^2 + rho^4 thin EE (T_rho H)^4 \
  &<= norm(G)_2^4 + 2 norm(G)_2^2 norm(H)_2^2 + norm(H)_2^4 = (norm(G)_2^2 + norm(H)_2^2)^2. $
The last expression is $norm(F)_2^4$.]

#stmt("Lemma 6 (small sets)")[Let $k = 2^j$ and $rho = 1 - 1\/k$. Let $F$ be a function on $Q$ with values in ${0, 1}$ and mean $M$. If $M <= epsilon^(4k)$, then $ip(F, T_rho F) <= epsilon M$.]
#proof[We show $ip(F, T_rho F) <= M^(1 + 1\/(4k))$. Let $sigma = rho^(2^i)$. Since $T_sigma$ is self-adjoint and $norm(F)_2^2 = M$, we have
$ ip(F, T_sigma F)^2 <= norm(F)_2^2 thin norm(T_sigma F)_2^2 = M thin ip(F, T_(sigma^2) F). $
Using this for $i = 0, ..., j - 1$ gives $ip(F, T_rho F) <= M^(1 - 1\/k) ip(F, T_tau F)^(1\/k)$ with $tau = rho^k = (1 - 1\/k)^k <= 1\/e$. So $3 tau^2 <= 1$, and Hölder's inequality and Lemma 5 give
$ ip(F, T_tau F) <= norm(F)_(4\/3) norm(T_tau F)_4 <= M^(3\/4) M^(1\/2) = M^(5\/4). $
The two estimates together give the exponent $1 - 1\/k + 5\/(4k) = 1 + 1\/(4k)$.]

= The cut inequalities

#stmt("Proposition 7")[Let $k = 2^j$, $0 < epsilon <= 1\/2$ and $K = (1\/epsilon)^(4k+1)$. Then $L(delta(S)) <= 0$ for every set $S$ of indices.]
#proof[Let $F$ be the indicator function of $S$ on $Q$, let $M$ be its mean, and let $v$ be the fraction of the copies of the centre that are in $S$. With $rho = 1 - 1\/k$ the pair $(y, y'')$ satisfies $EE F(y) F(y'') = ip(F, T_rho F)$. So the means of $delta(S)$ in (3) are
$ 2 M (1 - M), quad 2 (M - ip(F, T_rho F)), quad 2 v (1 - v), quad M (1 - v) + v (1 - M) $
for the pairs $(y, y')$, $(y, y'')$, $(a, b)$, $(a, y)$, and the bracket after $K$ is $(M - v)^2$. We have to show
#eq(4, $(1 - epsilon) M (1 - M) <= (M - ip(F, T_rho F)) + v (1 - v) + K/2 (M - v)^2.$)
All three terms on the right are nonnegative; the first one is $1/2 EE (F(y) - F(y''))^2$. Put $delta = epsilon^(4k)$, so that $K epsilon delta = 1$ and $delta <= 1\/2$.

If $M <= delta$, then the first term is at least $(1 - epsilon) M$ by Lemma 6. If $M >= 1 - delta$, we apply this to $1 - F$, which has the same first term and the same left side.

Let $delta < M < 1 - delta$. Then $M (1 - M) >= delta (1 - delta) >= delta\/2$. The function $q (1 - q)$ has Lipschitz constant $1$ on $[0, 1]$, so $M (1 - M) <= v (1 - v) + |M - v|$. Moreover
$ 2 |M - v| <= K (M - v)^2 + 1/K = K (M - v)^2 + epsilon delta <= K (M - v)^2 + 2 epsilon M (1 - M). $
Hence $M (1 - M) <= v (1 - v) + K/2 (M - v)^2 + epsilon M (1 - M)$, which implies (4).]

= The value and the normalization

#stmt("Lemma 8")[$L(log P) >= V$.]
#proof[Put $A = 1 + k$ and $X = p(y, y') = 1 + 2 k thin h(y, y')$. Then $EE X = A$ and $EE (X - A)^2 = 4 k^2 dot 1\/(4 N) = k^2\/N$. For $X, A >= 1$ we have
$ log X/A >= 1 - A/X = (X - A)/A - (X - A)^2/(X A) >= (X - A)/A - (X - A)^2, $
and therefore $EE log p(y, y') >= log(1 + k) - k^2\/N$. By Jensen's inequality $EE log p(y, y'') <= log(1 + 2 k dot 1\/(2k)) = log 2$. Finally $log p(a, b) = 0$ and $log p(a, y) = 1/2 log(1 + k)$. So
$ L(log P) = (1 - epsilon + K/2) thin EE log p(y, y') - EE log p(y, y'') - K/2 log(1 + k), $
and the two estimates show that this is at least $V$.]

#stmt("Lemma 9")[If $K >= 2$, then $epsilon <= D <= D'$.]
#proof[The number $-D$ is the value of $L$ at the function that is $1$ on all pairs of different indices and $0$ on the diagonal. The probabilities of $y = y'$, $y = y''$ and $a = b$ are $2^(-N)$, $(1 - 1\/(2k))^N$ and $1\/m$. So
$ D = -(1 - epsilon)(1 - 2^(-N)) + (1 - (1 - 1/(2k))^N) + (1 - 1/m) + K (1/(2m) + 2^(-N)/2). $
For the upper bound we omit the terms $-(1 - 1\/(2k))^N$ and $-1\/m$. For the lower bound we use that the second term is nonnegative and that $K\/(2m) >= 1\/m$.]

*Proof of Theorem 1.* We have $K >= 2$, so $D > 0$ by Lemma 9, and we can put $alpha = beta\/D$. The sum of its entries is $-1$. By Proposition 7 and (1) it is a reduced bounded ratio. By Lemmas 8 and 9 we have $log P^alpha = L(log P)\/D >= V\/D >= V\/D'$, since $V >= 0$. The rank is given by Lemma 4. #h(1fr) $square$

*Proof of Corollary 2.* Take $epsilon = 1\/2$ and $m = K$ in Theorem 1. Then $(1/2 + K/2) k^2\/N = (1 + K)\/(2K) <= 1$ and $D' <= 1 + 1/2 + 1/2 + 1/2 = 5/2$. The bound tends to infinity with $k$. #h(1fr) $square$

= Growth in terms of the rank

*Proof of Theorem 3.* We may assume $0 <= theta < 1$. Put $epsilon = (1 - theta)\/5$. Given a large $r$, put $N = r - 1$, and let $k = 2^j$ be the largest power of two with $K^2 k^2 <= N$, where $K = (1\/epsilon)^(4k+1)$ as before. Choose an integer $m > K\/epsilon$.

_The denominator._ We have $K\/(2m) <= epsilon$. Since $1\/epsilon <= K$, also $K\/epsilon <= K^2 <= N <= 2^N$, and so $(1 - epsilon + K\/2) thin 2^(-N) <= K thin 2^(-N) <= epsilon$. Hence $D' <= 1 + 3 epsilon$.

_The numerator._ We have $(1 - epsilon + K\/2) k^2\/N <= K k^2\/N <= 1$, and so $V >= (1 - epsilon) log(1 + k) - 2$.

_The rank._ By the choice of $k$, the number $N$ is smaller than $K^2 k^2$ formed with $2k$ instead of $k$, that is, $N < (1\/epsilon)^(16 k + 2) (2k)^2$. Taking logarithms gives $log r <= A k$ with $A = 18 log(1\/epsilon) + 5$. So $k$ tends to infinity with $r$, and $log log r <= log A + log(1 + k)$.

Since $theta = 1 - 5 epsilon$, we have $theta (1 + 3 epsilon) <= 1 - 2 epsilon$. Therefore
$ theta (1 + 3 epsilon) log log r <= (1 - 2 epsilon) (log A + log(1 + k)) <= (1 - epsilon) log(1 + k) - 2 <= V $
as soon as $epsilon log(1 + k) >= 2 + 2 log A$, which holds for all large $r$. Then $V >= 0$, and Theorem 1 gives $log P^alpha >= V\/D' >= theta log log r$. #h(1fr) $square$

= Formal verification

Theorem 1, Corollary 2 and Theorem 3 are verified in Lean 4 with Mathlib, both v4.35.0. The definitions and the proof of Theorem B of @hhsw are taken from the formalization of that paper by Google DeepMind @formal. The rest of the formal proof follows the steps above. The main statements are:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
theorem no_universal_constant :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (α : StrictUpperIndex n → ℝ),
      IsNormalizedReducedRatio α → optimalReducedConst (posLorentzianSet n) α ≤ C

theorem rank_growth {θ : ℝ} (hθ : θ < 1) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ (n : ℕ) (α : StrictUpperIndex n → ℝ),
      IsNormalizedReducedRatio α ∧ ∃ p ∈ posLorentzianSet n,
        (∀ i, p i i = 1) ∧ p.rank = r ∧ Real.log r ^ θ ≤ reducedMonomial p α
```
]

Here `posLorentzianSet n` is $Lor$, `reducedMonomial p α` is $P^alpha$, and `optimalReducedConst` is $f(alpha)$. The file `Statement.lean` restates both theorems with notions of Mathlib only, as `exists_unbounded` and `exists_rank_growth`.

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They were also accepted by `nanoda`, a type checker that is independent of Lean.

#block(breakable: false, width: 100%, align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.6pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `LorentzianRatios`)],
  table.hline(stroke: 0.4pt),
  [Matrix $P$, vector $beta$, number $D$], [`P`, `W`, `Dn`],
  [Lemma 4], [`rank_P`],
  [Lemma 5], [`bonami`],
  [Lemma 6], [`small_set`],
  [Proposition 7], [`W_cut_nonpos`, `real_ineq`],
  [Lemma 8], [`value_lower`, `mean_log_uniform`, `mean_log_noise`],
  [Lemma 9], [`Dn_bounds`],
  [Theorem 1], [`general_lower_bound`],
  [Corollary 2], [`explicit_lower_bound`, `no_universal_constant`],
  [Theorem 3], [`rank_growth`],
  table.hline(stroke: 0.7pt))))

= Remarks

+ By linear programming duality, a universal constant $c$ exists if and only if for all $n$ and all $P in Lor$ with unit diagonal the numbers $log p_(i j) + log c$, $i < j$, form a vector in the cut cone; see Theorem 4 of @jung. So Corollary 2 also says that no constant makes all these vectors embeddable in $ell_1$.
+ For fixed $epsilon = 1\/2$ the proof of Theorem 3 does not reach exponents above $1\/3$. Small values of $epsilon$ give every exponent below $1$. We have no upper bound for the growth, and we do not know whether the exponent $1$ is optimal.
+ The sizes are very large, and we made no attempt to reduce them. The construction is not suited for finding small examples.
+ On 25 December 2026 we searched arXiv, Zenodo, GitHub and the web for earlier answers to the question and found none. We may have missed some. Two preprints of the same week, @tang and @jung, describe the question as open.
+ The mathematics and the code were developed with AI assistance.

#set text(size: 9.2pt)
#bibliography("refs.yml", title: "References", style: "ieee")
