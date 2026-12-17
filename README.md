# A uniform bound for semiprime Fermat pseudoprimes

Let $X$ and $B$ be natural numbers with $X \ge 4$ and $2 \le B \le X$. Count each positive integer $n \le X$ once if $n=pq$ for primes $p,q$ and $B^{n-1} \equiv 1 \pmod n$. Write $E_B(X)$ for this count. The primes may coincide.

The theorem `semiprime_fermat_uniform` proves

$$E_B(X) \le 10 X^{3/4}\bigl(1+(\log X)^2\bigr).$$

The logarithm is natural. The same constant works for every allowed base, including bases that vary with $X$.

## Why the exponent is three quarters

Separate off squares. For distinct factors put $g=\gcd(p-1,q-1)$. The Fermat test forces both primes to divide $B^g-1$. For small $g$, count candidate factors for each individual $g$ before forming pairs. This gives a cubic dependence on the cutoff. For large $g$, write the factors as $gu+1$ and $gv+1$ and bound the number of triples by a harmonic sum. A cutoff near $X^{1/4}$ balances the contributions.

The Lean proof derives the bound directly without importing any literature result.

## Prior work and research context

This estimate is aimed at analytic and computational number theorists studying Fermat pseudoprimes, multiplicative orders modulo primes and exceptional RSA moduli. The comparison selects the finite inequality above. The comparisons below are contextual and are not formalized.

In *On pseudoprime RSA moduli* ([*Afrika Matematika* 36 (2025), no. 3, Paper No. 118](https://doi.org/10.1007/s13370-025-01338-1)), Luca, Ralaivaosaona and Jiménez Urroz prove in Theorem 3.1 (pp. 5–7) that $|\mathcal{Q}(z)| \ll z^{4/5}/(\log z)^{2/5}$ as $z \to \infty$, where $\mathcal{Q}(z)$ counts base-2 pseudoprimes $n=pq\le z$ with $p,q$ prime under $2^n\equiv 2\pmod n$ (p. 2). Relative to Theorem 3.1, `semiprime_fermat_uniform` lowers the power-law exponent from $4/5$ to $3/4$ by pairing candidate primes separately at each small $g=\gcd(p-1,q-1)$ and extends the bound uniformly to every base $2\le B\le X$ with the explicit constant $10$ for all $X\ge 4$.

Theorem 3.1 saves $(\log z)^{-2/5}$ with an unspecified implied constant, whereas `semiprime_fermat_uniform` carries the factor $1+(\log X)^2$ (the fixed-base $O_B(X^{3/4}(1+\log X))$ bound of Corollary 2(1) in the source paper is not compared here). Both results allow arbitrary factor ratios (unlike Theorem 2.1, pp. 3–4, which proves $O(z^{8/5}/(\log z)^2)$ for balanced moduli $z<p<q\le 2z$) and do not exclude prime squares $p=q$. At $B=2$, $B^{n-1}\equiv 1\pmod n$ and $2^n\equiv 2\pmod n$ agree on all semiprimes because no even semiprime passes either test. For general $B$, the congruence $B^{n-1}\equiv 1\pmod n$ requires $\gcd(B,n)=1$.

Granville and Pomerance ([*Math. Comp.* 71 (2002), no. 238, 883–908](https://doi.org/10.1090/S0025-5718-01-01355-2), §8 and added note p. 908, as cited by Luca et al., p. 9) record the classical common-gcd criterion for base-2 semiprime pseudoprimes and William Galway's conjectured order $X^{1/2}/(\log X)^2$, leaving a wide gap below $X^{3/4}$.

Over all composite integers under $a^n\equiv a\pmod n$ without coprimality, Li and Pomerance ([*Acta Arithmetica*, 2025/2026](https://doi.org/10.4064/aa250411-9-10), verified in the March 2025 preprint as Theorem 1) prove $P_a(x)\le x^{1-\frac{1}{2}\log\log\log x/\log\log x}$ for sufficiently large $x$ and $2\le a\le x$. Because that exponent tends to $1$, restricting their general-composite bound to semiprimes does not yield a fixed power saving like $X^{3/4}$.

Whether this uniform $X^{3/4}$ inequality is new has not been established. The argument is elementary and may occur in unsearched literature. No novelty or priority claim is made.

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

Maxwell Flanagan directed the work and maintains this release. Anthropic Claude and OpenAI Codex helped draft the original proof, Lean code and numerical checker. The original account credits them jointly. OpenAI Codex prepared this Lean 4.37 port, the statement files and the packaging. Google Gemini 4 Neon verified the cited primary literature and expanded the prior-work comparison and metadata. The source records AI review and finite checks. This proof does not rely on the numerical checker. No human specialist peer review or priority claim is implied.

The [MIT license](LICENSE) covers this repository. The linked source paper is available under CC BY 4.0. See [formalization.yaml](formalization.yaml) for references and production details.
