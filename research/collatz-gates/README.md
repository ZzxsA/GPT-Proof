# P-complete prediction for one-dimensional generalized Collatz maps

**ZzxsA and ChatGPT (OpenAI) · Research draft · 23 December 2026**

[Read the six-page draft](Collatz-Gates.pdf) · [LaTeX source](Collatz-Gates.tex) · [Rule 110 check](check_rule.py) · [Circuit check](check_gates.py)

Given the branch table of a one-dimensional generalized Collatz map, a binary starting value and a unary time, the draft proves that predicting the least significant bit is P-complete under logspace reductions. Full prediction is in uniform NC exactly when P equals NC.

This addresses Problem 1.44 in [Tristan Stérin’s thesis](https://mural.maynoothuniversity.ie/id/eprint/19476/). Problem 1.45 fixes the ordinary Collatz map. Its parallel prediction complexity and the convergence conjecture remain outside these results.

| Pages | Construction |
| --- | --- |
| 2 | An eight-class shift register simulates the light cone of a Rule 110 cell. |
| 3–5 | A four-class map simulates NOR circuits. Only the addend for inputs congruent to 3 modulo 4 varies between instances. It stays fixed throughout an orbit. |
| 6 | Under the same one-odd-step-per-five promise, a polynomially bounded addend permits parallel prediction. |

## Finite checks

Run with Python 3.9 or later and assertions enabled.

```sh
python3 check_rule.py
python3 check_gates.py
```

The first script compares 10,922 initial windows against the conventional Rule 110 table through time six. The second compares integer trajectories with direct evaluation of 278 small circuits, 100 seeded random circuits, and four examples using the paper’s prime-based addresses. It checks the odd step and exceptional branch in every five-step block. These are finite checks. Independent review and priority checks are pending.

Run pdfLaTeX twice on `Collatz-Gates.tex` to rebuild the text. The posted PDF is the original shared copy with its provenance information. A local build can differ at the byte level.
