# Rank Stability of Fourier Submatrices and Information Limits of Memory-Limited Fourier Computation

**Ziwei Hong and Mo Li** · GPT (OpenAI), AI contributor · Research manuscript, v2

[PDF](paper.pdf) · [LaTeX](main.tex) · [Original v1 source](../v1/main.tex)

This is the second edition of the same research work, first archived on 2026-12-29. The title has been updated to reflect the local read/memory application. The v1 source remains unchanged.

## Scope and relation to other work

- Theorems A–D concern relative support stability, coset covering, rank certificates and absolute-gap rank-preserving extensions. Equality itself is classical (Ylinen, 1989). The first-gap and rounded-rank draft results are consolidated and cited, not counted again as independent contributions. The cited P104/P108 inverse-cover drafts are the predecessors of the covering estimates.
- Theorems E–G and the prescribed-memory theorem apply Fourier rank structure to distinct reads in a fixed exact linear execution. They refine or consolidate the earlier local-window estimates and two-cut notes; they do not establish an unrestricted global complexity bound.
- [Memory capacity and local read counts for exact Fourier transforms](../../fourier-capacity/README.md) is the companion on asymptotic window behavior, capacity choice, rank recursion and chronological memory. Its general state-dimension criterion is a prerequisite of the present finite two-cut criterion.
- [Cache Size and the I/O Complexity of Exact Fourier Transforms](../../dft-cache/README.md) concerns block transfers with external intermediate space, a different model. [Fourier read prefixes](../../fourier-read-prefixes/v1/main.tex) concerns identifying group structure from read totals; it is separate. The [two follow-up directions](../../fourier-followups/README.md) concern growing-cache block I/O and uniform approximation of a continuous Fourier kernel.
- Prior research drafts may contain results not included here. They are not replaced or deleted by this edition.

## Revision and reproducibility

The proof of the simultaneous edit budgets has been amended to justify the strict bound on the number of filled points. The endpoint assertion in the counting corollary now distinguishes fixed support sizes from the statement allowing both sizes to vary. Additional references and the distinction between previous and new results are made explicit. This edition includes the subsequent two-window extensions. All mathematical labels from v1 are preserved.

The original v1 reported large finite computations. Their underlying scripts, complete cases and logs are not included here, so numerical aggregates have been omitted in v2 rather than asserted without the supporting material. The analytic proofs do not depend on enumeration. This is a research manuscript, not a certification that all computational checks have been independently reproduced.

Compile with a complete TeX Live installation:
```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
