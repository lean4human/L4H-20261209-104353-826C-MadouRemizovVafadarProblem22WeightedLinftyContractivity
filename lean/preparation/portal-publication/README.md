# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Problem 22 on weighted L∞-contractivity of operator semigroups

## Original statement

    In the setting below, does there always exist a real weight $g\in L^\infty(\Omega,\mu)$ with $g>0$ $\mu$-almost everywhere and $1/g\in L^\infty(\Omega,\mu)$ such that
    $$
    \|gT(t)f\|_\infty\le \|gf\|_\infty
    \qquad(t\ge 0,\ f\in L^2(\Omega,\mu)\cap L^\infty(\Omega,\mu))?
    $$
    The weight may depend on the semigroup. A single weight must work for all times and inputs.

## Source or original work

    Kodjo Raphaël Madou, Ivan Remizov and Reihaneh Vafadar (eds.), Open problems in one-parameter operator semigroups theory, arXiv:2410.00416v2 (2024), §6, p. 17, Problem 22. Problem 21 supplies the setting on pp. 15–16, including (1) and (3) on p. 16.

## Definitions and assumptions

    Let $(\Omega,\mu)$ be a $\sigma$-finite measure space. Put $H=L^2(\Omega,\mu;\mathbb C)$. Let $V\subseteq H$ be a dense complex subspace and let $a:V\times V\to\mathbb C$ be a closed sectorial sesquilinear form, linear in its first argument and conjugate-linear in its second. Its numerical range lies in $\{0\}\cup\{z\ne 0:|\arg z|\le\theta\}$ for some $0\le\theta<\pi/2$. Closedness means that $V$ is complete in the norm $(\operatorname{Re}a(u,u)+\|u\|_2^2)^{1/2}$.
    
    Let $A$ be the operator associated with $a$: $Au=h$ on $D(A)$ exactly when $u\in V$ and $a(u,v)=\int_\Omega h\,\overline v\,d\mu$ for all $v\in V$. The generator $-A$ gives the bounded analytic semigroup $T$ on $H$. Assume there is one real constant $M\ge1$ such that
    $$
    \|T(t)f\|_\infty\le M\|f\|_\infty
    \qquad(t\ge 0,\ f\in L^2(\Omega,\mu)\cap L^\infty(\Omega,\mu)).
    $$
    All $L^\infty$ norms are essential suprema for $\mu$.

## Source attribution

Authors: Kodjo Raphaël Madou, Ivan Remizov, Reihaneh Vafadar

Location: arXiv:2410.00416v2, §6, Problem 22 (p. 17), with Problem 21 (pp. 15–16) and equations (1) and (3) (p. 16).

Madou, Remizov and Vafadar edited the problem list. Section 6 is credited as communicated by Peer Kunstmann. Problem 22 is posed as a question in this version. The TrureTuring two-point matrix counterexample gives a negative answer by realizing the matrix as the operator of a form on the two-point counting-measure space.

Previous manuscript commit: `0b53d60adbcb5640cfd59673284a4e3af8cd8bc6`

## 中文题面

在下列设定中，是否总存在实权重 $g\in L^\infty(\Omega,\mu)$，满足 $g>0$ $\mu$-几乎处处且 $1/g\in L^\infty(\Omega,\mu)$，并且
$$
\|gT(t)f\|_\infty\le \|gf\|_\infty
\qquad(t\ge 0,\ f\in L^2(\Omega,\mu)\cap L^\infty(\Omega,\mu))?
$$
权重可以依赖于半群。同一个权重须对所有时间和输入成立。
