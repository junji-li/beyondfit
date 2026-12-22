# Beyond Fit · Lean 4 proofs

[Proof guide](COVERAGE.md) · [All imports](BeyondFit.lean) · [Manuscript](../manuscript.pdf) · [Online appendix](../online_appendix.pdf)

This package contains 88 Lean modules with 409 named theorems. The proofs were developed for the December 2026 draft G6_04. The accompanying paper and appendix are from the later G6_09_A revision. The formal statements retain their original notation and numbering. Correspondence with every statement in the revised paper has not been checked.

### Where to start

- [Finite risk comparison](BeyondFit/Fixed.lean#L58) gives the numerical bounds for a specific Gaussian experiment with fixed positive penalties.
- [Independent cell noise](BeyondFit/IIDResult.lean#L11) treats the small-noise limit separately.
- [Matched predictions](BeyondFit/RankOne.lean#L115) shows why two descriptions of the same candidate set can give identical reports.

Lean checks the formal implications under the hypotheses in each declaration. The checks do not establish the empirical assumptions, validate the SDID solver or reproduce the simulations or turnout analysis.

### Build

Use Lean 4.33.0 through elan. The [Lake configuration](lakefile.toml) pins Mathlib to commit `db584cd6d46c92f209a44c0f1c829460d327499d`. From this directory, with Git and Lake on the path, run

```sh
lake update
lake exe cache get
lake build BeyondFit
```

The first two commands require network access. If you already have a compiled Lake packages directory for the pinned Mathlib revision, you can run the audit directly with that directory.

### Check the proofs and their assumptions

The audit uses Bash, Git and Python 3.9 or later. From this directory with dependencies in `.lake/packages`, run

```sh
bash verify.sh --rebuild
```

To reuse an existing dependency cache, set `MATHLIB_PACKAGES` to its absolute path, ending in `.lake/packages`, before running the same command.

The [audit script](verify.py) checks the dependency graph and scans the proof modules for placeholders and additional axioms. It checks the combined declarations in a fresh Lean process with warnings treated as errors, inspects each theorem with `#print axioms`, rebuilds the individual modules and checks the umbrella import. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The audit writes a declaration index to `logs/index.tsv`, axiom dependencies to `logs/axioms.log` and build status to `logs/modules.tsv`. The final [Python check](gaussian_bounds.py) independently bounds the numerical constants using rational arithmetic. The Lean proofs do not rely on Python output.
