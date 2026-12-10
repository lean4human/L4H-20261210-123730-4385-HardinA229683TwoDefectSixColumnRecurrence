# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229683 recurrence for six-column two-defect three-colourings

## Original statement

    For each positive integer $n$, let $a(n)$ count the following $n\times 6$ arrays with entries in $\{0,1,2\}$. The bonds are exactly the two diagonals of every in-bounds $2\times 2$ block. A bond is a defect when its two endpoints have the same colour. Count arrays with exactly two defective bonds, in which every colour smaller than the colour of a cell already appears at an earlier cell in row-major order.
    
    Prove the recurrence recorded empirically in OEIS A229683 for every integer $n\ge 21$.
    
    $$
    \begin{aligned}
    a(n) &= 75a(n-1) - 2010a(n-2) + 19486a(n-3) \\
    &\quad {}+ 60075a(n-4) - 2206575a(n-5) + 7404210a(n-6) \\
    &\quad {}+ 70536825a(n-7) - 435322350a(n-8) - 601275555a(n-9) \\
    &\quad {}+ 8082823950a(n-10) - 6257717775a(n-11) - 54520532190a(n-12) \\
    &\quad {}+ 92909172825a(n-13) + 132368667075a(n-14) - 366499782594a(n-15) \\
    &\quad {}+ 470715894135a(n-17) - 282429536481a(n-18)
    \end{aligned}
    $$
    
    The coefficient at lag $16$ is zero.

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229683 (entry dated 27 September 2013). A229683, FORMULA, “Empirical: a(n) = 75*a(n-1) … for n > 20.” See NAME and OFFSET for the count and index convention.

## Definitions and assumptions

    Rows and columns are numbered from zero, with free boundaries. Row-major order is increasing order of $6i+j$ for the cell $(i,j)$. The counts are interpreted as integers in the recurrence.
