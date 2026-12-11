# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Lee–Yang property for Wilson loop polynomials of rooted trees

## Original statement

    For each rooted tree and each choice of data below, consider its polynomials in the symmetric and antisymmetric Wilson loop combinations. In the ratio variable $z=\lambda_2/\lambda_1$, these are
    $$
    P_+(z)=\frac{H_T(1,z)+H_T(z,1)}{(1-z)^2},
    \qquad
    P_-(z)=\frac{H_T(1,z)-H_T(z,1)}{1-z}.
    $$
    The divisions are exact in the polynomial ring. Does every complex zero of each of $P_+$ and $P_-$ lie on the unit circle?

## Source or original work

    Proposed by Bartomeu Fiol, Jairo Martínez-Montoya and Alan Rios Fukelman in their 2020 paper on the planar limit of superconformal quiver theories. Section Three, the conjecture following Equations Three dot Seven and Three dot Eight, on printed pages seventeen and eighteen. The rooted tree expansion is in Equation Three dot Five.

## Definitions and assumptions

    Let $T$ be any finite rooted tree with root $r$ and $m\ge 1$ edges. Choose any orientation of its edges. Fix a positive integer insertion order $\ell\ge 1$ and a multiset of $m$ integer edge totals, each at least two. For each assignment of the totals to the edges, write $n_e$ for the total on edge $e$. Sum over each split $1\le k_e\le n_e-1$, assigning $k_e$ to the source and $n_e-k_e$ to the target. At vertex $v$, form the list $A_v$ of its incident parts, with the additional entry $\ell$ at $r$. Write $d_v$ for the degree of $v$ in $T$ and $D_v$ for the sum of the entries of $A_v$.
    
    For a list of positive integers $(a_1,\ldots,a_h)$ with sum $D$, define the planar correlator factor from the paper by
    $$
    \mathcal V(a_1,\ldots,a_h)
    =\frac{(D-1)!}{(D-h+2)!}
      \prod_{i=1}^{h}\frac{(2a_i)!}{(a_i-1)!\,a_i!}.
    $$
    Define the contribution from the first gauge group by
    $$
    H_T(x,y)=\sum_{\text{assignments}}\ \sum_{\text{splits}}
     \left(\prod_{e}\binom{2n_e}{2k_e}\right)
     \left(\prod_{v}\mathcal V(A_v)\right)
     x^{D_r}\prod_{v\ne r}\bigl(x^{D_v}+(-1)^{d_v}y^{D_v}\bigr).
    $$
    In the assignment sum, permute the fixed list of totals among the edges. Repeated totals give the same multiplicity to each distinct assignment. This is the contribution of the chosen rooted tree to the coefficient at the fixed insertion order and formal product of zeta factors in the perturbative expansion, up to a common nonzero scalar. The second gauge group contributes $H_T(y,x)$.
