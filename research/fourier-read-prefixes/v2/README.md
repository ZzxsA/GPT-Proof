# Identifying Finite Abelian Groups from Fourier Read Prefixes

**Ziwei Hong and Mo Li** · GPT (OpenAI), AI contributor · Research manuscript, v2

[14-page IEEE two-column PDF](paper.pdf) · [LaTeX source](main.tex) · [Exact verification program](check.py) · [Verification output](checks.txt) · [Original v1 source](../v1/main.tex)

This is the second edition of the same work, first archived on 2026-12-29.
We retain all substantive mathematical claims of v1, reorder the exposition
around resource observations, and include the prefix-stability and unordered
robustness extensions. Both memory rules assume exact linear operations,
read-only input, no output rereads, and known group order/factorization.

## Relation to earlier work

- The unpublished companion *Recovering a finite abelian group from its
  optimal Fourier read count* (original version 22 December 2026) provides
  the prescribed-order cost, simultaneous prefix optimality, the full-count
  invariant, and prime-power single-total comparisons. These ingredients
  are recalled, not presented as independent new discoveries.
- This manuscript studies the exact first identifying prefix for general
  orders, robustness of ordered and unordered observations, adaptive and
  nonadaptive queries, and persistence and failures of scalar identification.
  It distinguishes the Fourier read-cost observation from the classical
  full element-order sequence (Cameron–Dey, 2025).
- The [rank stability manuscript](../../fourier-submatrix-rank/v2/README.md),
  [capacity manuscript](../../fourier-capacity/README.md) and
  [cache/I/O manuscript](../../dft-cache/README.md) study different claims
  and/or memory models. No general Fourier runtime or global DFT read
  lower bound is claimed here.

## Reproduction

Compile three times with pdfLaTeX and IEEEtran. The independent Python
program uses only the standard library and exact integers.

```sh
python3 check.py --small-prefixes
python3 check.py --skip-returns --threshold-max 1000000000
python3 check.py --weak --skip-returns --threshold-max 1000000000
```

These reproduce the two minimality searches, all 241 small prefix costs
in both models, all 2,828,685 refined-screen pairs and the 24,627,671
all-types totals under the weaker screen. The original v1 contains additional
reported computational checks; their original full case manifests and logs are
not bundled here. We omit the unreproduced numerical claims in this edition,
rather than asserting that their original supplement is present. The
analytic results do not depend on those additional checks.
