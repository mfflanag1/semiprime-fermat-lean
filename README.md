# A uniform bound for semiprime Fermat pseudoprimes

Let $X$ and $B$ be natural numbers with $X \ge 4$ and $2 \le B \le X$. Count each positive integer $n \le X$ once if $n=pq$ for primes $p,q$ and $B^{n-1} \equiv 1 \pmod n$. Write $E_B(X)$ for this count. The primes may coincide.

The theorem `semiprime_fermat_uniform` proves

$$E_B(X) \le 10 X^{3/4}\bigl(1+(\log X)^2\bigr).$$

The logarithm is natural. The same constant works for every allowed base, including bases that vary with $X$.

## Why the exponent is three quarters

Separate off squares. For distinct factors put $g=\gcd(p-1,q-1)$. The Fermat test forces both primes to divide $B^g-1$. For small $g$, count candidate factors for each individual $g$ before forming pairs. This gives a cubic dependence on the cutoff. For large $g$, write the factors as $gu+1$ and $gv+1$ and bound the number of triples by a harmonic sum. A cutoff near $X^{1/4}$ balances the contributions.

The [earlier base-two estimate](https://doi.org/10.1007/s13370-025-01338-1) gives context for the question. The Lean proof derives the bound directly.

## Correspondence with the source

The [source paper](https://github.com/mfflanag1/bitsandpieces/blob/661e2e8d7907523e34cc82d6293f2f97163f1ffd/semiprime-fermat/paper/semiprime_fermat.pdf) by Maxwell Flanagan gives the argument in Corollary 2, part (2). The compared theorem is the finite inequality. The asymptotic corollaries, comparisons with earlier exponents and questions of priority lie outside the comparison.

The port combines the five modules through the uniform bound from the Lean 4.32.1 development. It adapts the membership argument from Audit.lean to state the test directly as a congruence. The [earlier Lean sources](https://github.com/mfflanag1/bitsandpieces/tree/661e2e8d7907523e34cc82d6293f2f97163f1ffd/semiprime-fermat/lean) and [production notes](https://github.com/mfflanag1/bitsandpieces/tree/661e2e8d7907523e34cc82d6293f2f97163f1ffd/semiprime-fermat#readme) are pinned to the same source revision. This repository contains the proof development needed to check the selected statements.

## Checking the result

With [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
lake env lean Solution.lean
```

[Challenge.lean](Challenge.lean) gives the statements independently of the proofs. Only its theorem placeholders use `sorry`. [Solution.lean](Solution.lean) proves the statements and prints their axiom dependencies. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [workflow](.github/workflows/preflight.yml) runs Palomar’s mechanical checks. A workflow pass does not imply editorial acceptance or registration.

## Authorship and review

Maxwell Flanagan directed the work and maintains this release. Anthropic Claude and OpenAI Codex helped draft the original proof, Lean code and numerical checker. The original account credits them jointly. OpenAI Codex prepared this Lean 4.37 port, the statement files and the packaging. The source records AI review and finite checks. This proof does not rely on the numerical checker. No human specialist peer review or priority claim is implied.

The [MIT license](LICENSE) covers this repository. The linked source paper is available under CC BY 4.0. See [formalization.yaml](formalization.yaml) for references and production details.
