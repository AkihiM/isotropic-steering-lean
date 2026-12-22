# Steering of isotropic states in Lean 4

Formalization of Xiapeng Huang, [*The exact steering threshold of isotropic states in sufficiently large dimension*](https://doi.org/10.5281/zenodo.25162833), version 2, December 2026 (all-versions DOI). The mathematical text is unchanged from [version 1](https://doi.org/10.5281/zenodo.25162834).

The main declarations have no mathematical hypotheses. They prove the two main theorems, including the exact endpoint for all standard Borel outcomes, a common Haar parent throughout the compatible interval, a quantitative stability estimate with absolute constants, and the equality case. The project also proves the small-maxima and scalar comparison lemmas and the finite two-copy application. Lean proves that a dimension cutoff exists. The formalization neither computes its value nor extracts an effective upper bound.

## Start here

Read [GaussianDefs](C1/GaussianDefs.lean) and [Statements](C1/Statements.lean) first. They specify the probability law, frame, defects, centering, measurements, response kernels and the two propositions without the proof machinery. The short [Main](C1/Main.lean) module assembles the proofs. [PhysicalForm](C1/PhysicalForm.lean) states the result directly for the bipartite density matrix, including a matrix-entry formula for postprocessing the actual POVM in [Parent](C1/Parent.lean).

| Paper | Lean declaration |
|---|---|
| Theorem 1 | `C1.steering_threshold : C1.SteeringThreshold` |
| Theorem 1 with the tensor state and parent effects | `C1.isotropic_steering` |
| Theorem 2 | `C1.gaussian_stability : C1.GaussianStability` |
| Both theorems | `C1.paper : C1.GaussianStability ∧ C1.SteeringThreshold` |
| Lemma 3, with shifts, noise, conditioning and rescaling | `C1.Frame.small_maximum_law` |
| Lemma 4, with the same reference dimension for all three frame dimensions | `C1.scalar_lemma` |
| Two copies, finite witnesses and growth of the violation | `C1.activation`, `C1.steering_activation`, `C1.TwoCopies.ratio_asymptotics` |

In `SteeringThreshold` the sphere measure is chosen before the visibility, outcome space and POVM. A response kernel may depend on the measurement. Weak equality is tested on every complex vector. The entrywise identity in `isotropic_steering` uses the same kernel for all entries and measurable events. In `GaussianStability` the positive constant and the dimension cutoff precede the outcome count, the frame and the Hermitian data. Equality is with the baseline harmonic number.

## Reproduce

Install Git, Python 3.10 or newer and [elan](https://github.com/leanprover/elan). The project pins Lean 4.37.0 in `lean-toolchain` and the full dependency graph in `lake-manifest.json`. The direct dependency is Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

From the directory containing this file, run

```sh
python verify.py
```

The script creates a **new** temporary directory. By default it fetches the locked Git revisions and runs `lake exe cache get` to obtain dependency binaries. Network access is needed for missing tools or dependencies. The script builds the local library from source in batches, runs `lake build`, then `lake env lean Audit.lean`. The new directory and its `audit.txt` are retained for inspection. On Windows use a short, writable local path for the parent directory. The source directory does not need a `.lake` folder.

- `python verify.py --parent E:\ --batch 6` selects a temporary root and batch size. The default batch size is 2. Use `--serial` to reduce peak memory or `--batch 0` for ordinary Lake scheduling.
- `python verify.py --packages /path/to/.lake/packages` links existing trusted dependency checkouts and builds. The script checks their Git origins, commits and tracked changes before and after the build. Use this option only with trusted artifacts. No precompiled project modules are copied.
- `python verify.py --skip-cache` skips the Mathlib binary download when acquiring the sources. This can take much longer.
- `python verify.py --replay` adds `lake env leanchecker -v --fresh C1`. This replays the entire import closure and can take substantial time and memory.

A manual check in a disposable copy with the locked dependencies available is

```sh
lake build
lake env lean Audit.lean
```

## What the audit checks

[Audit.lean](Audit.lean) checks both closed declarations against their types and also expands the outer quantifiers. It checks a second assembly that uses the signed radial density. It prints the transitive axioms of the main and supporting results. A Lean environment traversal runs `collectAxioms` on every declaration in every imported project module, including private declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. [verify.py](verify.py) checks the module inventory against [C1.lean](C1.lean), screens the sources for proof escapes, checks the reports and coverage, and fails on any missing or unexpected audit result. Python orchestrates the checks. It supplies no mathematical facts.

Control cases include `qubit_obstruction`, the duplicate-coordinate and normalization tests in [GaussianControls](C1/GaussianControls.lean), two distinct failures of the lower bound when one centering equation is dropped in [Controls](C1/Controls.lean), and explicit frames in [Concrete](C1/Concrete.lean).

## Proof map

- **Section 2** uses spectral refinement, finite-dimensional separation, a compact space of couplings, cylinder events and disintegration. The size-biased Gaussian direction gives an invariant sphere probability. The necessity proof integrates a pointwise maximum, avoiding any measurability assumption in the choice of setting. See `Dual`, `Refinement`, `Borel*`, `GaussianSphere`, `Necessity`, `Sufficiency` and `TwoCopies*`.
- **Section 3** uses `Volume*` for the determinantal law, `BL*` for Gaussian Brascamp–Lieb including bounded measurable tests, `Small*` for conditional small maxima, and `Winner*` and `PinVariance` for moments.
- **Sections 4–5** give `C1.gain`. The `Pair*` files quantify the near tie. `Windows` fixes the same cutoff in both geometric estimates.
- **Sections 6–7** give `C1.error`. Smooth tests, Gaussian integration by parts and shell limits give the boundary formulas in `ErrorIntegral*` and `Moment*`. See `ScalarExact` for the uninflated pointwise bound. `Flip*`, `Face*`, `Residual*` and `Restoration` treat changes of disks and compression. The main route cancels the leading terms at a fixed complex coordinate. `RadiusRotation` and `SignedRadius` also recover the signed density for all measurable sets of squared radii.
- **Assembly** uses `C1.stability_of_gain_error`, `C1.Frame.equality_iff` and `C1.threshold_of_stability`. Intermediate implications take analytic estimates as arguments to make the proof modular. The final declarations discharge those arguments.

The proof follows the mathematical claims, with some different intermediate arguments. The fourth-moment comparison is proved for the affine Hermitian quadratic forms used in the argument. Background literature, the open questions and a general theory of all real Gaussian polynomials are outside the scope of the project. Formal verification and peer review serve different purposes.

## Author and verification

Xiapeng Huang used OpenAI GPT-6.3 Astra (via Codex) for the formalization and Anthropic Claude Opus 5.6 (via Claude Code) to rebuild the project from a clean copy and compare the definitions and theorem statements with the paper.

## License

The Lean project is distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE). The article is a separate work.
