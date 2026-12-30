# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact defects and index gaps for Pascal row sums

## Original statement

    For each integer $n\ge 0$ put $h=\lfloor n/2\rfloor$ and $B_k=\binom{n}{k}$. The distinct entries in row $n$ of Pascal's triangle are $B_0,\ldots,B_h$. Form the set
    $$S_n=\{B_i+B_j:0\le i\le j\le h\},\qquad M_n=\binom{h+2}{2}.$$
    A pair may use the same entry twice. Each pair is unordered and each sum is counted only once. There are $M_n$ pairs.
    
    Let $$L=\{6,7,19,52\}\cup\{d^2-t:d\in\mathbb Z,\ d\ge4,\ t\in\{2,3,4\}\}.$$ Check the following observations for every $0\le n\le1000$.
    
    If $n\in L$ then $|S_n|=M_n-1$. Otherwise $|S_n|=M_n$.
    
    Whenever $i<r\le s<j\le h$ and $B_i+B_j=B_r+B_s$, the indices satisfy $r-i\le3,\ s-r\le1,\ j-s\le2$.

## Source or original work

    Felix Huber stated the finite observation and full conjecture. The Lean reduction by PieLord757 gives the listed direction, and Jakeybakeypants proves necessity through row four hundred.

## Definitions and assumptions

    For each integer $n\ge 0$ put $h=\lfloor n/2\rfloor$ and $B_k=\binom{n}{k}$. The distinct entries in row $n$ of Pascal's triangle are $B_0,\ldots,B_h$. Form the set
    $$S_n=\{B_i+B_j:0\le i\le j\le h\},\qquad M_n=\binom{h+2}{2}.$$
    A pair may use the same entry twice. Each pair is unordered and each sum is counted only once. There are $M_n$ pairs.
