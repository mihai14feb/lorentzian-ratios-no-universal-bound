# Normalized bounded ratios of Lorentzian matrices have no universal bound

Status, 2026-12-25: Theorem 1, Corollary 2 and Theorem 3 are formalized in Lean 4 ([Main.lean](lean/LorentzianRatios/Main.lean),
[Growth.lean](lean/LorentzianRatios/Growth.lean)). Not reviewed by a human expert.

**Setting** (Huang–Huh–Soskin–Wang, arXiv 2510.25030). `L_n^+` = symmetric n×n matrices with positive entries and at most one
positive eigenvalue. By their Theorem B, a reduced bounded ratio is a vector α = (α_ij)_{i<j} with α·δ(S) ≤ 0 for every cut
vector δ(S). It is normalized if Σα = −1. Let f(α) be the supremum of P^α = Π_{i<j} p_ij^{α_ij} over P ∈ L_n^+ with unit diagonal.

**Theorem 1.** Let k = 2^j, 0 < ε ≤ 1/2, K = (1/ε)^{4k+1}, and let m, N ≥ 1 be integers. Put

V = (1−ε) log(1+k) − log 2 − (1 − ε + K/2) k²/N and D' = 1 + ε + K/(2m) + (1 − ε + K/2) 2^{−N}.

If V ≥ 0, there are an explicit normalized reduced bounded ratio α and an explicit P ∈ L_n^+, n = m + 2^N, with unit diagonal and
rank N + 1, such that log P^α ≥ V/D'.

**Corollary 2.** For every k = 2^j there are such α and P with rank N + 1, N = 2^{4k+1}k², and log P^α ≥ (2/5)(½ log(1+k) − log 2 − 1), as
soon as the right side is nonnegative. In particular no constant bounds f(α) for all n and all normalized reduced bounded ratios α.

**Theorem 3.** For every θ < 1 there is r₀ such that for every r ≥ r₀ there are a normalized reduced bounded ratio α and a P ∈ L_n^+
with unit diagonal and rank r (for some n) with P^α ≥ (log r)^θ.

Corollary 2 answers the question in footnote 3 of arXiv 2510.25030v3 in the negative.

## 1. The matrix

Let Q = {−1,1}^N. The index set consists of m copies a of a centre o and of the points y ∈ Q. With the form
⟨(s,u),(s',u')⟩ = ss' − u·u' on R^{1+N} take o = (1,0) and y ↦ (√(1+k), √(k/N) y). The Gram matrix P has at most one positive
eigenvalue. If h(y,y') is the fraction of coordinates where y and y' differ, then

p(a,b) = 1, p(a,y) = √(1+k), p(y,y') = 1 + 2k·h(y,y').

So P ∈ L_n^+ with unit diagonal, n = m + 2^N.

**Rank.** The rank of P is N + 1. It is at most N + 1 because the vectors lie in R^{1+N} and the form is nondegenerate there. It is
at least N + 1 because the vectors span R^{1+N}: if y and y^l differ only in coordinate l, then y − y^l is a nonzero multiple of the
l-th space vector, and o is the time vector.

## 2. The ratio

Let y, y' be independent uniform points of Q. Let (y,y'') be a correlated pair: y uniform, and y'' obtained from y by flipping each
coordinate independently with probability 1/(2k), so with correlation ρ = 1 − 1/k. Let a, b be independent uniform copies of o.
For a symmetric function d on pairs of indices with zero diagonal put

L(d) = (1−ε) E d(y,y') − E d(y,y'') − E d(a,b) − K(E d(a,y) − ½E d(a,b) − ½E d(y,y')).

L is linear in d, so L(d) = Σ_{i<j} β_ij d_ij for an explicit vector β.

## 3. L ≤ 0 on cuts

A cut is given by a function s with values in {0,1} on the indices, d = (s_i − s_j)². Let F be its restriction to Q, M = E F, and let
v ∈ [0,1] be the mean of s over the copies of o. Let T_ρ be the noise operator, T_ρF(y) = E[F(y'')|y]. Then

L(d) = 2(1−ε)M(1−M) − 2(M − ⟨F,T_ρF⟩) − 2v(1−v) − K(M−v)².

**Lemma (small sets).** If M ≤ ε^{4k}, then ⟨F,T_ρF⟩ ≤ εM.

*Proof.* We show ⟨F,T_ρF⟩ ≤ M^{1 + 1/(4k)}. T_ρ is self-adjoint and T_ρ^i = T_{ρ^i}. By Cauchy–Schwarz, ⟨F,TF⟩² ≤ ‖F‖²‖TF‖² = M⟨F,T²F⟩ for
T = T_ρ^i. Using this j times, ⟨F,T_ρF⟩ ≤ M^{1−1/k}⟨F,T_{ρ^k}F⟩^{1/k}. Here r = ρ^k = (1−1/k)^k ≤ 1/e < 1/√3, so ‖T_rF‖_4 ≤ ‖F‖_2 (Bonami),
and by Hölder ⟨F,T_rF⟩ ≤ ‖F‖_{4/3}‖T_rF‖_4 ≤ M^{3/4}M^{1/2} = M^{5/4}. ∎

*Bonami's inequality for 6r² ≤ 2*, by induction on N: write f = g + x h with g, h not depending on the last coordinate x. Then T_rf = T_rg + r x T_rh, and
E(T_rf)⁴ = E(T_rg)⁴ + 6r²E(T_rg)²(T_rh)² + r⁴E(T_rh)⁴ ≤ ‖g‖⁴ + 2‖g‖²‖h‖² + ‖h‖⁴ = ‖f‖_2⁴, by Cauchy–Schwarz and the induction hypothesis.

**Proposition.** (1−ε)M(1−M) ≤ (M − ⟨F,T_ρF⟩) + v(1−v) + (K/2)(M−v)². So L ≤ 0 on every cut.

*Proof.* Put δ = ε^{4k}, so Kεδ = 1.
- If M ≤ δ, then M − ⟨F,T_ρF⟩ ≥ (1−ε)M by the lemma, and this is at least the left side.
- If M ≥ 1−δ, apply this to 1−F. The quantity M − ⟨F,T_ρF⟩ = ½E(F(y)−F(y''))² does not change.
- If δ < M < 1−δ, then M(1−M) ≥ δ/2. Since q(1−q) is 1-Lipschitz on [0,1], M(1−M) ≤ v(1−v) + |M−v|. Also
  2|M−v| ≤ K(M−v)² + 1/K = K(M−v)² + εδ ≤ K(M−v)² + 2εM(1−M). Together M(1−M) ≤ v(1−v) + (K/2)(M−v)² + εM(1−M). ∎

## 4. The value on P

Write ℓ = E log p(y,y') and ℓ' = E log p(y,y'').

- ℓ' ≤ log(1 + 2k/(2k)) = log 2 by Jensen.
- ℓ ≥ log(1+k) − k²/N. Indeed, for x, A ≥ 1 we have log(x/A) ≥ 1 − A/x = (x−A)/A − (x−A)²/(xA) ≥ (x−A)/A − (x−A)². Take x = 1 + 2k·h(y,y') and
  A = 1 + k. Then E x = A and E(x−A)² = 4k²·1/(4N) = k²/N.

Hence L(log P) = (1−ε)ℓ − ℓ' − K(½log(1+k) − ½ℓ) ≥ (1−ε)log(1+k) − log 2 − (1 − ε + K/2)k²/N = V.

## 5. Normalization

Let D = −Σβ = −L(1), where 1 is the function equal to 1 on all pairs of different indices. Counting the coincidences,

D = −(1−ε)(1−2^{−N}) + (1 − (1−1/(2k))^N) + (1 − 1/m) + K(1/(2m) + 2^{−N}/2).

Since K ≥ 2, this gives ε ≤ D ≤ D'. So α = β/D is a normalized reduced bounded ratio, and log P^α = L(log P)/D ≥ V/D' if V ≥ 0. This
proves Theorem 1.

Corollary 2 is the case ε = ½, m = K = 2^{4k+1}, N = Kk²: then V ≥ ½log(1+k) − log 2 − 1 and D' ≤ 5/2. The bound tends to ∞ with k. ∎

## 6. Growth in terms of the rank

*Proof of Theorem 3.* We may assume 0 ≤ θ < 1. Put ε = (1−θ)/5. Given r, put N = r − 1 and let k = 2^j be the largest power of 2 with
K²k² ≤ N, where K = (1/ε)^{4k+1}. Choose m > K/ε. Then K/(2m) ≤ ε. Moreover K/ε ≤ K² ≤ N ≤ 2^N, so (1 − ε + K/2)2^{−N} ≤ ε and D' ≤ 1 + 3ε. Also
(1 − ε + K/2)k²/N ≤ 1, so V ≥ (1−ε)log(1+k) − 2.

By the choice of k, N is smaller than the same expression for 2k, so log r ≤ Ak with A = 18 log(1/ε) + 5. So k → ∞ as r → ∞, and
log log r ≤ log A + log(1+k). Since θ(1+3ε) ≤ 1 − 2ε,

θ(1+3ε) log log r ≤ (1−2ε)(log A + log(1+k)) ≤ (1−ε)log(1+k) − 2 ≤ V

as soon as ε log(1+k) ≥ 2 + 2 log A, which holds for all large r. Theorem 1 gives log P^α ≥ V/D' ≥ θ log log r. ∎

## Remarks

- With ε = ½ fixed, this argument does not reach exponents above 1/3 in Theorem 3. Taking ε small gives every exponent below 1.
- The construction is explicit but very large. It is not meant to give small examples.
