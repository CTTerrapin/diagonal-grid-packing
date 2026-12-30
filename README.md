# Packing colorings of the diagonal grid below the conjectured bound

**C. T. Terrapin** · Research preprint · 30 December 2026

[Read the paper](Packing.pdf) · [Main Lean theorems](Main.lean) · [Construct a coloring](packing.py) · [LaTeX source](Packing.tex)

Consider an infinite chessboard. Squares of one color must be more than one king move apart. For every other color, two squares of that color must be more than $k$ king moves apart.

[Conjecture 5 of Kittipassorn and Suriya](https://arxiv.org/pdf/2509.16573v1#page=26) predicts the minimum number of colors for even $k\ge8$. Explicit colorings beat that prediction at **18, 22, 24, 26 and every even radius from 30 onward**.

| Radius | Predicted minimum | Colors sufficient |
| ---: | ---: | ---: |
| 18 | 277 | 276 |
| 22 | 404 | 403 |
| 24 | 476 | 475 |
| 26 | 555 | 554 |
| 30 | 730 | 729 |
| 42 | 1,399 | 1,397 |

The saving over the conjectured value is

$$
\left\lfloor\frac{k}{6}\right\rfloor-\left\lfloor\frac{k+4}{8}\right\rfloor+\mathbf{1}_{k\equiv22\pmod{24}}.
$$

In particular the saving is unbounded. These are upper bounds on the true minimum.

## How it works

Map a square to $z=x-(k+1)y$. Choose the first color using a periodic set of integers. Give the remaining integers successive colors in cyclic order, skipping positions already selected. Every square of side $k+1$ maps to an interval of $(k+1)^2$ consecutive integers. Counting these intervals proves that the reused colors are sufficiently far apart.

The [rounded intervals](Universal.lean) and [rank argument](Rank.lean) yield the two floor terms in the saving. A [different periodic pattern](Bonus.lean) adds one more color of saving when the radius is 22 modulo 24.

## Replay Lean

With elan installed, run these commands in a clean checkout. The first run needs internet access for mathlib and its dependencies. Both Lean and mathlib are pinned to v4.19.0.

```sh
lake update
lake exe cache get
lake env bash replay.sh
```

[Main.lean](Main.lean) contains `Diagonal.uniform_bound` and `Diagonal.below_conjecture`. [Diagonal.lean](Diagonal.lean) defines the coloring condition on the entire integer plane using Chebyshev distance. The formal results use only `propext`, `Classical.choice` and `Quot.sound`. The finite checks in [Case22.lean](Case22.lean) use kernel reduction. The replay prints the axiom dependencies.

| File | Scope |
| --- | --- |
| [Result.lean](Result.lean) | Uniform interval construction and the explicit case at 18 |
| [Case22.lean](Case22.lean), [Bonus.lean](Bonus.lean) | A 531-position certificate and its infinite generalization |
| [ExactLimit.lean](ExactLimit.lean), [RankLimit.lean](RankLimit.lean) | Exact and asymptotic limits for the rounded-interval palette formula |
| [LinearRunLimit.lean](LinearRunLimit.lean) | Upper limit on savings from the two span inequalities in the paper. The text proves that the constructions satisfy them. |
| [Radius.lean](Radius.lean), [Sharp.lean](Sharp.lean) | Uncompressed colorings and their limiting coefficient |
| [Extended.lean](Extended.lean), [Density.lean](Density.lean), [Factor.lean](Factor.lean) | An alternative construction based on odd divisors and a proof that its exceptions have density zero |

## Independent checks and remaining cases

Python 3.9 or later suffices to check examples. The function `ranked(k)` returns a callable `color(x, y)`. It checks every window in a period and the forbidden differences. Set `use_six=False` to use the original rounded intervals alone.

```sh
python3 packing.py 18 22 24 26 30 42
python3 packing.py > run.txt
diff examples.txt run.txt
```

At $k=8,10,12,14,16,20,28$ an exhaustive [finite-state computation](word_sieve.cpp) rules out a strict improvement **when the low color is determined by the single coordinate $z$**. The high colors are unrestricted. The [argument](word_sieve.tex) covers nonperiodic words as well. The enumeration is separate from Lean. These seven cases remain open here for general two-dimensional low sets.

```sh
g++ -O3 -std=c++17 word_sieve.cpp -o word_sieve
./word_sieve > states.txt
diff sieve.txt states.txt
```

To rebuild the paper, run `pdflatex Packing.tex` twice with [bonus.tex](bonus.tex), [word_sieve.tex](word_sieve.tex) and [run_limit.tex](run_limit.tex) beside it. Check an unmodified checkout with `sha256sum -c SHA256SUMS`.

## Provenance

This public preprint has not been peer reviewed. C. T. Terrapin is a pen name. The author commissioned the investigation and authorized publication. OpenAI's ChatGPT and Codex selected the problem, developed the constructions and arguments, wrote the manuscript and code, and ran the checks. Independent review is welcome.
