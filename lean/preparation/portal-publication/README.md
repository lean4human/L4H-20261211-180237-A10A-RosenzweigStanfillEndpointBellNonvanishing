# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bell polynomial nonvanishing for endpoint residues

## Original statement

    Let $B_k$ be the Bernoulli numbers with $B_1=-\tfrac12$, and set $S_2=(s_k^{(2)})_{k\ge 1}$ with $s_k^{(2)}=-B_k/k$.
    
    For a sequence $S=(s_i)_{i\ge 1}$ and a nonnegative integer $n$, define
    $$
    p_{n,S}(t)=\sum_{k=0}^{n}\frac{(-1)^k}{k!}\,\widehat B_{n,k}(s_1,\ldots,s_{n-k+1})\,t^k.
    $$
    
    The partial ordinary Bell polynomial is
    $$
    \widehat B_{n,k}(z_1,\ldots,z_{n-k+1})
    =\sum_{\substack{\sum_{i=1}^{n-k+1}r_i=k\\
                     \sum_{i=1}^{n-k+1}i\,r_i=n}}
      \frac{k!}{\prod_{i=1}^{n-k+1}r_i!}\prod_{i=1}^{n-k+1}z_i^{r_i}.
    $$
    The sum runs over tuples of nonnegative integers $(r_1,\ldots,r_{n-k+1})$ satisfying both displayed constraints.
    
    Show that $p_{2+2m,S_2}(-2m)\ne 0$ for every positive integer $m$.
    
    At each diagonal endpoint $x=y\in\{-1,1\}$, Theorem One dot Five gives the residue of $K_2(t,x,y)$ at the possible simple pole $t=-2m$ as $e^{2m\gamma_E}p_{2+2m,S_2}(-2m)$, where $\gamma_E$ is the Euler–Mascheroni constant.

## Source or original work

    Bart Rosenzweig and Jonathan Stanfill, On the fundamental solutions of two nonlocal parabolic equations related to logarithmic Laplacians, first arXiv version, June 2, 2026. Open Problem One dot Six, item one, on page four.

## Definitions and assumptions

    The polynomial coefficients and the evaluation point lie in $\mathbb Q$, so the nonvanishing can be stated over $\mathbb Q$.
