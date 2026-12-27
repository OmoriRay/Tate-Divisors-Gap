# Divisor products, additive transfers and integral descent

**Sole responsible author** omoriray

Preprint v2.0.0 | December 27, 2026 (2026-12-27)

[Public PDF](paper/main.pdf) | [LaTeX](paper/main.tex) | [Submission PDF](paper/tlms-submission.pdf) | [Submission LaTeX](paper/tlms-submission.tex) | [Citation](CITATION.cff)

Both editions use identical standalone sources. The **Methodology and AI Assistance Disclosure**
appears in Section 1.1. OpenAI and Gemini assisted with mathematical research,
preparation of the text, internal auditing and computational verification.
OpenAI Codex prepared the English editions and ran the checks. The preprint
has undergone internal review. No external peer review is claimed.

## Theorem A. The transfer lattice and its sharp maximum

In degree $d$ on $d$ polynomial variables let $M_d$ be the largest index
of transferred products of invariant linear forms in the invariant lattice.
For every $d\ge5$,

$$
M_d=2^{A_d}3^{C_d},\qquad
A_d=[z^d]\frac{z^2}{(1-z^2)(1-z)^{d-2}},\qquad
C_d=[z^d]\frac{z^3}{(1-z^3)(1-z)^{d-3}}.
$$

Exactly the $\binom d3$ symmetric groups on a triple fixing its complement
attain this maximum. In degree four a triple gives 48 and the full
symmetric group gives 96. For $N_d=\binom{2d-1}{d}$ and $\lambda=\log_2 3$,

$$
\frac{\log_2 M_d}{N_d}
=\frac1{12}+\frac{\lambda}{56}
+\frac1d\left(\frac{17}{216}+\frac{69\lambda}{2744}\right)+o(d^{-1}).
$$

In the independent limit model the same triple uniquely maximizes the
score up to relabelling and deletion of fixed letters. The second largest
score **in this model** is $1/9$, attained exactly by two or three
independent swaps of disjoint pairs.

For any degree and any stable monomial ideal, each surviving monomial
orbit contributes a cyclic quotient. Its order is the size of the image
of the monomial stabilizer on the positive support. Iterating restriction,
conjugation, multiplication and additive transfer preserves the lattice.

The geometric maximum is taken over **products of Weil restrictions of
projective $d$-space** with $d$ geometric factors over varying finitely
generated fields. The index compares the geometric Chow image with the
subgroup from pushed-forward divisor products. For $d\ge5$ it equals
$M_d$ precisely for the permutation images above. The counts refer to
labelled images. Arbitrary twisted forms are outside this corollary.

| Degree | Labelled subgroups | Conjugacy classes | Maximum index | Maximizers |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 2 | 1 |
| 3 | 6 | 4 | 6 | 1 |
| 4 | 30 | 11 | 96 | 1 |
| 5 | 156 | 19 | 221,184 | 10 |
| 6 | 1,455 | 56 | $2^{46}3^{11}$ | 20 |
| 7 | 11,300 | 96 | $2^{166}3^{39}$ | 35 |

## Divisors, surfaces and descent

- **Theorem B** identifies the torsion in the integral divisor cokernel
  with the $\ell$-primary part of the finite descent obstruction for
  invertible $\ell$. A separate realization theorem gives every finite
  abelian Picard obstruction over each fixed $\mathbb F_q(t)$, including
  the characteristic-primary part. Each subgroup has minimum common
  splitting degree equal to its exponent.
- **Theorem C** bounds the order of the $n$-torsion in the Brauer
  restriction kernel by a divisor of $n^{r_m}$ under the flat Lefschetz
  hypotheses over finite fields. Here $r_m$ is the Picard rank difference.
- **Theorem D** identifies the kernel after cyclic descent over a finite
  field with $H^1(G,M)$ under the surface hypotheses and equality of
  ranks. It gives the integral lattice index and the torsion corrections.
  The final section treats general finite Galois groups separately.

## Reproduce

Use Python 3.10 or newer with assertions enabled, Node.js 22 or newer,
and native Tectonic 0.17.0. The checks use the standard libraries only.
Run from the repository root.

~~~sh
python -B scripts/verify_certificates.py
node .github/check.mjs
~~~

The [certificate suite](scripts/verify_certificates.py) checks the order
table, 174 cycle types, 15,266 degree and type pairs, 15,368 independently
recomputed coefficient rows, and both first-order terms using integers
and exact fractions. It enumerates all labelled subgroups in degrees two
through seven. It also checks transfer lattices, Schubert products, cyclic
lifts, field norms, periodic ranks and cohomology calculations. The
proofs for unbounded degrees appear in Sections 2 through 4.

The Node check includes the certificate suite. It checks metadata,
authorship, ASCII sources, edition equality, references and citations.
It rebuilds both PDFs in isolated directories, checks the full logs and
compares page commands, extracted text, destinations and links against
the distributed PDFs.

To regenerate both PDFs, run `python -B scripts/check_pdfs.py --build`.
The helper invokes `tectonic --keep-logs` for each source and removes
temporary files after inspection. On Windows it adds `--only-cached`
and uses a temporary local Fontconfig configuration, so the TeX resources
must already be cached.
