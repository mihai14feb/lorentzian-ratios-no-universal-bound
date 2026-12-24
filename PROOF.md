# Normalized bounded ratios of Lorentzian matrices have no universal bound

Status, 2026-12-25: formalized in Lean 4 ([Main.lean](lean/LorentzianRatios/Main.lean)), except for the rank of the matrix and the
remarks at the end. Not reviewed by a human expert.

**Setting** (Huang–Huh–Soskin–Wang, arXiv 2510.25030). `L_n^+` = symmetric n×n matrices with positive entries and at most one
positive eigenvalue. By their Theorem B, a reduced bounded ratio is a vector α = (α_ij)_{i<j} with α·δ(S) ≤ 0 for every cut
vector δ(S). It is normalized if Σα = −1. Let f(α) be the supremum of P^α = Π_{i<j} p_ij^{α_ij} over P ∈ L_n^+ with unit diagonal.

**Theorem.** For every k = 2^j ≥ 2 there are an explicit normalized reduced bounded ratio α and an explicit P ∈ L_n^+ with unit
diagonal and rank N + 1, N = 2^{4k+1}k², such that log P^α ≥ (2/5)(½ log(1+k) − log 2 − 1) as soon as the right side is
positive. In particular no constant bounds f(α) for all n and all normalized reduced bounded ratios α.

This answers the question in footnote 3 of arXiv 2510.25030v3 in the negative.

## 1. The matrix

Fix k = 2^j ≥ 2 and put K = 2^{4k+1}, N = Kk², m = K. Let Q = {−1,1}^N. The index set consists of m copies a of a centre o and of the
points y ∈ Q. With the form ⟨(s,u),(s',u')⟩ = ss' − u·u' on R^{1+N} take o = (1,0) and y ↦ (√(1+k), √(k/N) y). The Gram matrix P
has at most one positive eigenvalue and rank N + 1. If h(y,y') is the fraction of coordinates where y and y' differ, then

p(a,b) = 1, p(a,y) = √(1+k), p(y,y') = 1 + 2k·h(y,y').

So P ∈ L_n^+ with unit diagonal, n = m + 2^N.

## 2. The ratio

Let y, y' be independent uniform points of Q. Let (y,y'') be a correlated pair: y uniform, and y'' obtained from y by flipping each
coordinate independently with probability 1/(2k), so with correlation ρ = 1 − 1/k. Let a, b be independent uniform copies of o.
For a symmetric function d on pairs of indices with zero diagonal put

L(d) = ½E d(y,y') − E d(y,y'') − E d(a,b) − K(E d(a,y) − ½E d(a,b) − ½E d(y,y')).

L is linear in d, so L(d) = Σ_{i<j} β_ij d_ij for an explicit vector β.

## 3. L ≤ 0 on cuts

A cut is given by a function s with values in {0,1} on the indices, d = (s_i − s_j)². Let F be its restriction to Q, M = E F, and let
v ∈ [0,1] be the mean of s over the copies of o. Let T_ρ be the noise operator, T_ρF(y) = E[F(y'')|y]. Then

L(d) = M(1−M) − 2(M − ⟨F,T_ρF⟩) − 2v(1−v) − K(M−v)².

**Lemma (small sets).** ⟨F,T_ρF⟩ ≤ M^{1 + 1/(4k)}.

*Proof.* T_ρ is self-adjoint and T_ρ^i = T_{ρ^i}. By Cauchy–Schwarz, ⟨F,TF⟩² ≤ ‖F‖²‖TF‖² = M⟨F,T²F⟩ for T = T_ρ^i. Using this j times,
⟨F,T_ρF⟩ ≤ M^{1−1/k}⟨F,T_{ρ^k}F⟩^{1/k}. Here r = ρ^k = (1−1/k)^k ≤ 1/e < 1/√3, so ‖T_rF‖_4 ≤ ‖F‖_2 (Bonami), and by Hölder
⟨F,T_rF⟩ ≤ ‖F‖_{4/3}‖T_rF‖_4 ≤ M^{3/4}M^{1/2} = M^{5/4}. ∎

*Bonami's inequality for 6r² ≤ 2*, by induction on N: write f = g + x h with g, h not depending on the last coordinate x. Then T_rf = T_rg + r x T_rh, and
E(T_rf)⁴ = E(T_rg)⁴ + 6r²E(T_rg)²(T_rh)² + r⁴E(T_rh)⁴ ≤ ‖g‖⁴ + 2‖g‖²‖h‖² + ‖h‖⁴ = ‖f‖_2⁴, by Cauchy–Schwarz and the induction hypothesis.

**Proposition.** M(1−M) ≤ 2(M − ⟨F,T_ρF⟩) + 2v(1−v) + K(M−v)². So L ≤ 0 on every cut.

*Proof.* Put δ = 2^{−4k}, so K = 2/δ.
- If M ≤ δ, then M^{1/(4k)} ≤ ½, so M − ⟨F,T_ρF⟩ ≥ M/2 and M(1−M) ≤ M is at most the first term.
- If M ≥ 1−δ, apply this to 1−F. The quantity M − ⟨F,T_ρF⟩ = ½E(F(y)−F(y''))² does not change.
- If δ < M < 1−δ, then M(1−M) ≥ δ/2. Since q(1−q) is 1-Lipschitz, M(1−M) ≤ v(1−v) + |M−v|, and
  |M−v| ≤ (K/2)(M−v)² + 1/(2K) = (K/2)(M−v)² + δ/4 ≤ (K/2)(M−v)² + ½M(1−M). Move the last term to the left and double. ∎

## 4. The value on P

Write ℓ = E log p(y,y') and ℓ' = E log p(y,y'').

- ℓ' ≤ log(1 + 2k/(2k)) = log 2 by Jensen.
- ℓ ≥ log(1+k) − k²/N. Indeed, for x, A ≥ 1 we have log(x/A) ≥ 1 − A/x = (x−A)/A − (x−A)²/(xA) ≥ (x−A)/A − (x−A)². Take x = 1 + 2k·h(y,y') and
  A = 1 + k. Then E x = A and E(x−A)² = 4k²·1/(4N) = k²/N.

Hence L(log P) = ½ℓ − ℓ' − K(½log(1+k) − ½ℓ) ≥ ½log(1+k) − log 2 − (K+1)k²/(2N) ≥ ½log(1+k) − log 2 − 1.

## 5. Normalization

Let D = −Σβ = −L(1), where 1 is the function equal to 1 on all pairs of different indices. Counting the coincidences,

D = −½(1−2^{−N}) + (1 − (1−1/(2k))^N) + (1 − 1/m) + K(1/(2m) + 2^{−N}/2).

With m = K ≥ 2 this gives 0 < D ≤ 2 + (K+1)2^{−N}/2 ≤ 5/2. So α = β/D is a normalized reduced bounded ratio, and
log P^α = L(log P)/D ≥ (2/5)(½log(1+k) − log 2 − 1) when the bracket is positive. The right side tends to ∞ with k. ∎

## Remarks

- In terms of the rank r = N + 1 this gives sup f ≥ κ(log r)^{1/5} with an absolute κ > 0. Taking N/(Kk²) and m/K large improves the exponent 1/5 to any number below 1/3.
- The construction is explicit but very large. It is not meant to give small examples.
