# Exact defects and index gaps for Pascal row sums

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Pairwise sums in a row of Pascal’s triangle by Felix Huber

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A394/A394957.seq

Paper 6b353820621aa56c5369fffd / 3 / root

SHA-256: 47e362979502fda733a62993e302e3d74c0d27e7b0a2d84f49fa3e1640a0b39a

OEIS A394957, revision fifteen, lines two through eleven and fourteen. Finite classification, defect and gap bounds through row one thousand.

Numbers k for which the pairwise sumset of the distinct binomial coefficients in row k of Pascal's triangle is not maximal.
All terms of A028347, A028872 and A008865 from their 3rd terms onward belong to this sequence.
The three infinite quadratic families arise from local collisions among binomial coefficients. The family d^2 - 4 comes from binomial(n, m - 2) + binomial(n, m + 2) = 2*binomial(n, m); the families d^2 - 3 and d^2 - 2 are obtained from this by Pascal propagation.
Besides 6, 7 and the three quadratic families, the only additional known terms are 19 and 52. The sporadic term 19 arises from binomial(19, 4) + binomial(19, 7) = 2*binomial(19, 6). The sporadic term 52 arises from binomial(52, 16) + binomial(52, 21) = binomial(52, 19) + binomial(52, 20).
Computations for all n <= 1000 found no further terms.
Every collision binomial(n, i) + binomial(n, j) = binomial(n, r) + binomial(n, s) with i < r <= s < j <= floor(n/2) corresponds to an equality of two disjoint block sums of Delta(k) = binomial(n, k + 1) - binomial(n, k). Experimentally, in all collisions found up to n <= 1000 one has r - i <= 3, s - r <= 1 and j - s <= 2.
For all n <= 1000, the defect binomial(floor(n/2) + 2, 2) - #{binomial(n, i) + binomial(n, j) : 0 <= i <= j <= floor(n/2)} is either 0 or 1, and is 1 exactly for the terms of this sequence up to this bound.
Conjecture: The sequence is {6, 7, 19, 52} union {d^2 - 4, d^2 - 3, d^2 - 2 : d >= 4}, sorted increasingly.
