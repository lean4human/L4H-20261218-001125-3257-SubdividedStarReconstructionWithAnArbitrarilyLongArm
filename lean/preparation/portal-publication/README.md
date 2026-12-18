# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Reconstructing subdivided stars with one arbitrarily long arm from composition multisets

## Original statement

    Does there exist an integer $k>1$ such that for every nonnegative integer $B$ there is an integer $\ell>B$ for which the subdivided star $S_{1,k,\ell}$ is reconstructable from its full subgraph composition multiset?
    
    For each such $\ell$, reconstructability means that for every finite alphabet $\Sigma$ with at least two symbols, any two vertex labelings $\lambda_1,\lambda_2$ of the fixed graph $G=S_{1,k,\ell}$ with equal composition multisets admit a graph isomorphism $\varphi\colon G\to G$ satisfying $\lambda_1(v)=\lambda_2(\varphi(v))$ at every vertex $v$.

## Source or original work

    Antoine Dailly and Tuomo Lehtilä, Reconstructing graphs with subgraph compositions, arXiv 2504.00169v1, Section 6, p. 28. See Definitions 1 and 2 on p. 3 and the subdivided star notation in Section 1.3 on p. 4.

## Definitions and assumptions

    The graph $S_{1,k,\ell}$ consists of a center attached to one endpoint of each of three disjoint paths on $1$, $k$, and $\ell$ vertices. Each labeling assigns one symbol to every vertex. For each nonempty vertex subset $U$ inducing a connected subgraph, form the vector whose $\sigma$ coordinate is the number of vertices of $U$ labeled $\sigma$. The full composition multiset contains one occurrence of this vector for each such $U$, including repeated occurrences of the same vector.
    
    The parenthetical sum question in Section 6 has two readings. Definition 1 prints the single vector $S=\sum_{t=1}^{|V(G)|} S_t$, where $S_t$ is the sum of the vectors from connected induced subgraphs on $t$ vertices. The proof of Theorem 21 uses the family $(S_t)_{t=1}^{|V(G)|}$ indexed by the number of vertices.
