# Two return words at each Farey step

A missing step in the argument about a fixed point that locally touches the diagonal is to identify the paths a constrained binary word can follow. Suppose $\alpha$ is irrational and lies between Farey neighbors $b/n<a/m$ with $an-bm=1$. Put $L=m+n$ and $k=a+b$. Suppose every subword of length $t<L$ has either $\lfloor t\alpha\rfloor$ or $\lceil t\alpha\rceil$ zeros.

There is a distinguished factor of length $L-2$. From any position it occurs within the next $L$ starting positions. At each occurrence, the next one starts **exactly $m$ or $n$ positions later**. Both the intervening word and the two digits flanking the distinguished factors are determined by which return occurs. Lean proves these statements for the Farey brackets used in the fixed-contact argument, with $m\ge2$. [Return words](FareyReturnCoding.lean) · [Boundary digits](RauzyBoundarySymbols.lean)

## How to read the words

Each length-$L-1$ factor has a unique integer state $h$ between 0 and $L-1$. Its first $t$ digits contain $\lfloor(h+tk)/L\rfloor$ zeros. At length $L-2$ just two states have the same factor, namely $k-1$ and $k$. This factor is the distinguished one. Shifting one digit advances the state by $k$ modulo $L$, with a choice between the two labels at their common factor. [Unique states and the single collision](RauzyResidueProfiles.lean) · [Irrational-slope factors](RauzyLegalFactors.lean) · [Overlapping states](RauzyLegalWalk.lean)

The identity $km= aL-1$ gives the two return times. Starting at $h=k$, the first positive return occurs at $m$ and the first $t$ digits up to that return contain $\lfloor((t+1)a-1)/m\rfloor$ zeros. Starting at $h=k-1$, the time is $n$ and the corresponding count is $\lfloor(t+1)b/n\rfloor$. At the $m$ return the digit immediately after the initial distinguished factor and the digit immediately before the next distinguished factor are both 0. At the $n$ return they are both 1. [First-return proof](RauzyReturnWalks.lean)

The result converts a local digit-count condition into a precise rule about two return words. The fixed-point conjecture still requires an argument controlling the possible returns at all relevant depths. [Contact argument](NoFixedContact.md) · [Independent integer check](verify_farey_return_coding.py)

