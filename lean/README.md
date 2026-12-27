<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The main results are proved given the published and textbook results listed below. They are hypotheses of the Lean theorems. No axiom is added to Lean’s three standard ones.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs in the library | passed |
| nanoda | An independent proof checker verified the exported proofs for six statements | passed |
| Comparator | The six proved theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_navier_stokes_double_exponential/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Two Exponentials Suffice to Bound 3D Navier–Stokes Speed in Terms of the Critical Lebesgue Norm

Dave Goel · [Paper](https://doi.org/10.5281/zenodo.25675591) · [Guide and full input list](WHAT_TO_READ.md) · [Statement map](CLAIM_MAP.tsv)

Given the analytic inputs below, for a classical unforced incompressible flow at viscosity one, a uniform spatial L³ bound A ≥ 2 controls speed times the square root of elapsed time by exp(exp(C A^C)). The constant is independent of total energy and time. Here a classical solution is smooth with spatial L² bounds for both fields and all mixed derivatives on compact time subintervals. It leaves open whether finite-time breakdown occurs.

## Results and assumptions

Every result below is conditional. The external results, including Tao’s Lemma 4.1 and Proposition 4.3 and Jia and Šverák’s Theorem 2.1, are explicit inputs to the Lean theorems. Their proofs are not formalized here. The same applies to the textbook estimates described below and in the guide. No computer verification of numerical data is assumed.

* **Theorem 5.1** also treats spatial derivatives of every order, with constants depending on the order. Its hypothesis `Regular.GlobalInputs` includes the inputs to Proposition 2.1 and Lemma 3.1. These include the heat and projected heat estimates, Sobolev and energy theory, bounded mild contraction, pressure localization, the Duhamel difference formula, Newton potential and harmonic estimates, mixed Hölder, interior linear estimates, the vorticity identity, scaling, smooth extension and cutoffs, Tao's Lemma 4.1 and Proposition 4.3, and Jia and Šverák's Theorem 2.1. **Corollary 5.2** uses in addition bounded mild existence, uniqueness, agreement with classical solutions and bounded classical continuation for flow on [0,T), T > 0. It gives an infinite limit superior for the normalized logarithmic integral at breakdown.
* **Theorem 6.1** uses `Inside.LocalInputs`. It bounds speed in an interior cylinder at each scale r > 0 from a uniform spatial L³ bound A ≥ 2 over B(x,4r) on [t−4r²,t]. The solution is smooth on an open neighborhood of the larger closed cylinder. It assumes no pressure norm. Its inputs include linear interior estimates, the double Riesz transforms and their localization bounds, heat estimates, harmonic mean values, integration, interpolation, mollifier bounds and potential estimates, the drift case of Jia–Šverák, both Tao estimates, extension, cutoffs and the vorticity identity. **Corollary 6.2** adds the local Riesz pressure and harmonic interior bounds. For smooth flow on Ω × (T−τ,T), Ω open and τ > 0, the local blowup statement assumes bounded local energy, a square integrable gradient and pressure integrable to power 3/2 up to the terminal time on each interior ball and shorter time interval. The local energy inequality uses test functions supported before that time.
* **Proposition 7.1** uses `Counting.CountInputs` for mild and energy theory, cylinder integration, cutoffs, scaling, Sobolev, Hölder, centered pressure estimates and Jia–Šverák. Write H(r) for the kinetic energy at T−r² on the set where speed exceeds a/(2r), divided by r. For each sufficiently small a > 0 and each 0 < r < √T, at most C H(r) balls of radius C(1+H(r)^(5/3)) r cover the singular set. The constants may depend on a. The number of singular points is bounded by C times the lower limit of H(r), hence by a constant times the lower limit of the cubed weak L³ norm. The weak L^p estimate uses the same inputs. The quadratic gradient bound adds local and homogeneous Sobolev estimates and the energy inequality.
* **Proposition 4.1 and Corollaries 4.2 and 5.3** share one tail threshold with Proposition 7.1 for each sufficiently small positive speed threshold. The joint assertion uses both the global and counting inputs, compactness, the energy inequality, weak testing and solenoidal density. At a singular point it gives persistent annular energy, including at the weak L² trace at T. In every neighborhood of that point it gives a late-time cubic integral lower bound when the scales with H(r) ≤ L have positive lower logarithmic density below a fixed positive radius strictly less than √T.
* The library proves **Lemma A.1** from cutoff, Stokes, caloric, vector calculus and elliptic estimates, and **(2.9)** from Tao's Proposition 4.3, smooth extension and the vorticity identity. These supporting results, the initial L³ consequence, the general finite family estimate, Proposition 2.1, Lemma 3.1 and the weak L^p and gradient variants are proved in the library outside the six comparisons.

In both neighborhood conclusions the usual integral applies on every measurable neighborhood. For an arbitrary neighborhood Lean uses restricted outer measure. The same lower bounds already hold on a smaller open ball.

The [guide](WHAT_TO_READ.md) explains the assumptions, including standard estimates also discussed in the paper, and the differences between the arguments. Historical comparisons and claims of novelty are outside the formalization.

## Reproduction

Run from this directory with the pinned toolchain and Mathlib.

```sh
lake exe cache get
lake build
lake env lean PrintAxioms.lean
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

`CriticalFlow/Paper/Statements.lean` contains the twelve main and supporting declarations and imports three further results from `CriticalFlow/Consequences.lean`. `RegistrySolution.lean` imports the proofs. `RegistryChallenge.lean` is a separate list of comparison problems with intentionally open proof bodies. It is never imported by the solution. Comparator checks agreement with these Lean statements. Matching the statements to the paper requires reading the mathematics.

Copyright (C) Dave Goel 2026–present. Licensed under CC-BY-NC-SA-4.0. See the root LICENSE and NOTICE for the terms and earlier work.
