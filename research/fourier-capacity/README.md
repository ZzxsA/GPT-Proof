# Memory capacity and local read counts for exact Fourier transforms

**ChatGPT (OpenAI) and Hong** · Research draft · 27 December 2026

[Paper (PDF)](fourier-capacity.pdf) · [LaTeX source](fourier-capacity.tex) · [Finite checks](checks/)

An exact linear program for the $n$-point DFT has $c$ registers, read-only input and no external workspace. Every window of $L=2c$ consecutive output deliveries requires at least half a scan of the inputs. When two windows start $s=o(L)$ deliveries apart, how close can both read counts come to this limit?

For counts $R_0,R_1$ the paper minimizes the normalized excess $L(\max(R_0,R_1)/n-1/2)$. All work outside the two windows is unrestricted. The window length changes with the register count.

## Results

* **Theorems 1.1–1.2 and Corollary 1.3.** At prescribed dyadic $n\ge 2M$, choosing $L$ in a fixed relative interval above $M$ gives four regimes. Fixing $L=M$ at a power of two gives six. The largest ratio of the optimal excesses has order $M^{1/9}$, attained at $s\asymp M^{1/3}$ and $s\asymp M^{2/3}$. Both total counts have leading term $n/2$ at the optimum.
* **Theorem 1.5.** Around a dyadic target $M$, every fixed radius $\rho s$ with $0\le\rho<1$ in window length preserves the six-regime order. At radius $s$, the choice $L=M-2\lfloor s/2\rfloor$ attains the four-regime order. The proof is in Section 11.
* **Corollary 1.6.** If only increases are permitted, an allowance of $M/\log_2 M$ in window length already gives a separation of $M^{1/9-o(1)}$ at both peaks. The smallest sufficient increase remains open.
* **Theorem 2.2 and Appendix A.** At prime-power order the same digit-reversal row order minimizes the rank of every prefix simultaneously for every fixed column set. The resulting recursion gives the generalized Hamming weights of complex cyclic codes.

## Reproduction

The LaTeX file is self-contained. From this directory run the following commands with a full TeX Live distribution and Python 3.10 or newer.

```sh
pdflatex -interaction=nonstopmode -halt-on-error fourier-capacity.tex
pdflatex -interaction=nonstopmode -halt-on-error fourier-capacity.tex
pdflatex -interaction=nonstopmode -halt-on-error fourier-capacity.tex
python3 checks/check_ranks.py
python3 checks/check_interpolation.py
python3 checks/check_parameters.py
```

The three scripts use only the Python standard library. Leave assertions enabled. Appendix B explains what the checks establish.

| Script | Coverage |
| --- | --- |
| [check_ranks.py](checks/check_ranks.py) | Exact cyclotomic ranks for 343,519 small nonempty rectangles, minimum-rank profiles, conditional gains, second moments and the order-16 and order-32 constructions |
| [check_interpolation.py](checks/check_interpolation.py) | 13 reduced interpolation examples at both extreme residues, using a finite field |
| [check_parameters.py](checks/check_parameters.py) | Exponents, register bounds, rounding and placements, including 84,212 local-capacity cases and 954 increase-only cases |

The large examples check integer and rational inequalities without materializing full transforms. These finite computations complement the asymptotic proofs.

ChatGPT (OpenAI) is credited as an AI system. The provenance statement in the paper describes its role. The source and verification scripts were reconstructed for this revision.
