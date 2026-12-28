# Affine stabilizers of thin additive bases in cyclic groups

[Typeset manuscript](../output/pdf/affine-stabilizers.pdf) · [Standalone TeX](affine-stabilizers.tex) · [Project overview](../README.md) · [Audit](../lean/Audit.lean) · [Recorded rebuild](../verification/full.txt) · [Sources and attribution](../references/README.md)

This is a private working draft dated 27 December 2026. No authors or affiliations have been assigned. AI tools assisted with the research, formalization, programs and writing. The work has not been submitted or externally reviewed. Before any public use, check attribution, the current literature, the mathematical arguments and the disclosure requirements of the intended venue.

## Results and scope

Lean checks the explicit finite stabilizer and orbit inequalities, the odd-prime case, the uniform representation bound 4,608 and the growth consequence for every exponent below three halves. The [uniform stabilizer proof](../统一下界.md) is also formalized, including the weighted disjointness lemma, cancellation at prime powers, the three test points and the elementary estimate for the totient. This gives $N_m\gg\sqrt m\,\varphi(m)$ for every positive modulus and $N_m\gg m^{3/2}/\log\log m$ for $\log m\ge5$. The [alternative argument](../加强证明.md) using arbitrary real weights and triples of transformations is a separate paper proof. Neither a matching upper bound for the number of optimal subsets nor eventual monotonicity is claimed.

## Rebuild the proof

Run the commands from the project directory containing `lean/`, `paper/` and `tools/`. The recorded run used Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Python 3.12. The package contains the toolchain selector, dependency manifest and local proof sources. The compiler, dependencies and build caches are external.

For an existing checkout, set `RUZSA_PROJECT` to the directory containing `.lake/packages` for the pinned project. Optionally set `RUZSA_LEAN` to the Lean binary. Run the following command, or use `& .\verify.ps1` on Windows.

~~~text
python -B -X utf8 tools/verify.py
~~~

This checks the toolchain and all nine Git revisions, compiles each project module with warnings as errors, and inspects the output from `#print axioms`. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Use `--lean-only` to skip the finite Python checks. On a newly provisioned machine, the alternative Lake route is to enter `lean/`, retain the pinned manifest and run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`. Provisioning may require network access.

## Reproduce the finite examples

~~~text
python -B tools/census.py 19
python -B tools/census.py 10007 --basis
python -B tools/check.py
python -B tools/check_linear.py
~~~

The first command counts all optimal subsets before identifying affine orbits. The second constructs a basis of bounded multiplicity. It makes no optimality assertion about that basis. The third command includes an exhaustive census through modulus 20. The fourth checks multiplicities in fragmentation, the nonzero translations modulo 32, and the squarefree-divisor identities through modulus 10,000. The project audit covers 172 declarations.

## Typeset the paper

The TeX source contains its own references. With a populated local Tectonic bundle and an existing `output/pdf/` directory, run

~~~text
tectonic -C --untrusted -o output/pdf paper/affine-stabilizers.tex
~~~

The `-C` flag restricts Tectonic to cached resources. Alternatively run XeLaTeX twice. The PDF is supplied for reading without a TeX installation.
