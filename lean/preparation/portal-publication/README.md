# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum Vertex Connectivity of Shape L Graphs

## Original statement

    For each integer $d\ge3$, determine the smallest possible vertex connectivity of a $d$-regular graph of shape $(L)$.
    
    For each such $d$, enumerate all labelled graphs of this class on at most $d(d+1)$ vertices, and put their vertex connectivity values in $S_d$, retaining values in $\{0,\ldots,d\}$. Prove that every graph in the class, of any order, has its vertex connectivity in $S_d$. Prove that there is an $m\in S_d$ such that every graph $G$ in the class satisfies $\kappa(G)\ge m$. Thus $m=\min S_d$ is the requested minimum and a graph in the finite search attains it.

## Source or original work

    Nino Bašić and Primož Potočnik, Connectivity of graphs with two edge orbits, arXiv:2612.18646v1, 2026. Section 6, Concluding remarks, printed page 15, paragraph 2, second question.

## Definitions and assumptions

    All graphs are finite, simple, connected and $d$-regular. Shape $(L)$ means that the full automorphism group has exactly two vertex orbits $U$ and $W$ and exactly two orbits of unordered edges. These edge orbits consist of the edges inside $U$ and the edges between $U$ and $W$, respectively. Each is nonempty, and $W$ is independent. Both subtypes $(L_1)$ and $(L_2)$ are allowed.
    
    For a connected noncomplete graph $G$, the vertex connectivity $\kappa(G)$ is the smallest size of a vertex set whose deletion disconnects $G$. For a complete graph, set $\kappa(K_n)=n-1$.
