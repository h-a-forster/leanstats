# leanstats

[![CI](https://github.com/h-a-forster/leanstats/actions/workflows/ci.yml/badge.svg)](https://github.com/h-a-forster/leanstats/actions/workflows/ci.yml)

**In plain English:** Statistical methods rely on mathematical guarantees—like "this multiple-testing correction keeps false positives below 5%" or "this confidence interval covers the true probability at least 95% of the time." Textbooks prove those theorems on paper, often glossing over edge cases like discrete data, tied p-values, or boundary outcomes. A proof assistant like Lean 4 lets a computer verify every single logical step down to basic axioms, leaving zero hidden assumptions or gaps.

`leanstats` provides complete, machine-checked Lean 4 (`v4.35.0` + mathlib) proofs of three foundational statistical guarantees (54 declarations, 946 lines), with zero `sorry`, `admit`, `native_decide`, or custom axioms:
- **Holm's step-down procedure (and Bonferroni):** Proves strong family-wise error rate control at level `α` under arbitrary dependence between p-values, and proves equivalence to the textbook sorted step-down algorithm regardless of how ties are broken.
- **Clopper–Pearson confidence intervals:** Proves exact coverage `≥ 1 - α` for every true success probability `p ∈ [0, 1]` and sample size `n`, including closed forms at the boundaries and unique-root characterization of interior endpoints.
- **Ville's inequality:** Proves the core supermartingale bound behind modern anytime-valid sequential testing (`P(∃ k, M_k ≥ ε) ≤ E[M₀] / ε`) in finite-horizon, infinite-horizon, divided, and supremum forms.

<details>
<summary>Key terms (plain English)</summary>

- **Lean 4 & mathlib:** A formal proof assistant and its community mathematics library where every theorem is checked step-by-step by a small trusted kernel.
- **Family-Wise Error Rate (FWER) & Holm's procedure:** When running many hypothesis tests at once, FWER is the chance of making *even one* false discovery; Holm's step-down rule adjusts the thresholds to cap that risk at `α`.
- **Super-uniform (valid) p-value:** A p-value whose chance of falling below any threshold `t` under the null hypothesis is at most `t`—a condition that holds for discrete and conservative tests, not just continuous ones.
- **Clopper–Pearson interval:** The classic "exact" binomial confidence interval for a proportion (e.g., conversion rate) guaranteed never to dip below its nominal `1 - α` coverage at any sample size.
- **Supermartingale & Ville's inequality:** A non-negative random process whose expected value never increases over time (like a fair or unfavorable betting game); Ville's inequality bounds the chance it ever crosses a high threshold `ε` at any stopping time.
- **Kernel replay (`leanchecker`):** Re-verifying the compiled proofs independently through Lean's external checker to ensure no proof was bypassed or smuggled into the environment.

</details>

---

## Technical Overview

Machine-checked proofs, in Lean 4 (`v4.35.0`) with mathlib (`v4.35.0`), of three core
frequentist and sequential statistical guarantees (54 declarations, 946 lines):

1. **Holm's step-down procedure controls the family-wise error rate** at level `α` for any
   finite family of hypotheses under arbitrary dependence between the p-values, for every set
   of true nulls (strong control), with Bonferroni as a corollary and equivalence to the
   textbook sorted procedure independent of tie-breaking.
2. **Clopper–Pearson intervals have coverage at least `1 - α`** for every success probability
   `p ∈ [0, 1]` and every number of trials `n`, with closed forms at the boundaries, unique-root
   characterisation of interior endpoints, and a general super-uniformity lemma for distribution
   functions on countable orders and `ℝ`.
3. **Ville's inequality**: a non-negative supermartingale exceeds `ε` at any time (in finite-horizon,
   infinite-horizon, divided, and supremum forms) with probability at most `E[M₀] / ε`.

There is no `sorry`, `admit`, `native_decide`, or new `axiom`. Every declaration depends only
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
[LeanStatsTest/Axioms.lean](LeanStatsTest/Axioms.lean) sweeps the library on every build,
[scripts/check_no_sorry.sh](scripts/check_no_sorry.sh) scans for kernel bypasses, and CI replays
the compiled environment through `leanchecker`.

## Theorem inventory

All declarations live in the `LeanStats` namespace.

| Result | Declarations | File |
|---|---|---|
| Super-uniform (valid) p-values | `IsValidPValue`, `IsValidPValue.measure_le_le` | [LeanStats/PValue.lean](LeanStats/PValue.lean) |
| Holm strong FWER control (`ℝ≥0∞` and `ℝ`) | `HolmRejects`, `holm_fwer_le`, `holm_fwer_le_real` | [LeanStats/Holm.lean](LeanStats/Holm.lean) |
| Bonferroni FWER control (corollary) | `BonferroniRejects`, `bonferroni_fwer_le` | [LeanStats/Holm.lean](LeanStats/Holm.lean) |
| Equivalence with sorted step-down (`α ≥ 0`) | `StepDownRejects`, `holmRejects_iff_stepDownRejects`, `exists_monotone_comp_equiv` | [LeanStats/HolmStepDown.lean](LeanStats/HolmStepDown.lean) |
| Super-uniform CDF (countable orders & `ℝ`) | `measure_setOf_measure_Iic_le`, `measure_setOf_measure_Iic_le_real`, `measure_cdf_le` | [LeanStats/ClopperPearson.lean](LeanStats/ClopperPearson.lean) |
| Clopper–Pearson coverage (`≥ 1 - α`) | `clopperPearson`, `binomial_clopperPearson_not_mem_le`, `one_sub_le_binomial_clopperPearson`, `HasLaw.one_sub_le_clopperPearson` | [LeanStats/ClopperPearson.lean](LeanStats/ClopperPearson.lean) |
| Clopper–Pearson closed forms & unique roots | `coe_cpUpper_zero`, `coe_cpLower_self`, `cpLower_le_cpUpper`, `strictMono_binomial_real_Ici`, `strictAnti_binomial_real_Iic`, `binomial_real_Ici_eq_iff`, `binomial_real_Iic_eq_iff` | [LeanStats/ClopperPearson.lean](LeanStats/ClopperPearson.lean) |
| Ville's inequality (`∃ k ≤ n`, `∃ k`, `sup_k`) | `Supermartingale.mul_measure_exists_le_le`, `Supermartingale.mul_measure_exists_le`, `Supermartingale.measure_exists_le_le_div`, `Supermartingale.mul_measure_le_iSup` | [LeanStats/Ville.lean](LeanStats/Ville.lean) |
| Worked examples & axiom audit | concrete checks; `#audit_leanstats_axioms` | [LeanStatsTest/Examples.lean](LeanStatsTest/Examples.lean), [LeanStatsTest/Axioms.lean](LeanStatsTest/Axioms.lean) |

## What is proved

All names are in the `LeanStats` namespace.

### Valid p-values ([LeanStats/PValue.lean](LeanStats/PValue.lean))

```lean
def IsValidPValue (μ : Measure Ω) (p : Ω → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, μ {ω | p ω ≤ t} ≤ ENNReal.ofReal t
```

A p-value is a real random variable that is *super-uniform* under the null. Continuity,
measurability and independence are not assumed, so discrete and conservative tests are
covered.

### Holm and Bonferroni ([LeanStats/Holm.lean](LeanStats/Holm.lean), [LeanStats/HolmStepDown.lean](LeanStats/HolmStepDown.lean))

```lean
def HolmRejects (α : ℝ) (p : ι → ℝ) (i : ι) : Prop :=
  ∀ j, p j ≤ p i → p j ≤ α / #{k | p j ≤ p k}

theorem holm_fwer_le (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ι → Ω → ℝ}
    {I₀ : Finset ι} (hp : ∀ i ∈ I₀, IsValidPValue μ (p i)) (α : ℝ) :
    μ {ω | ∃ i ∈ I₀, HolmRejects α (fun j ↦ p j ω) i} ≤ ENNReal.ofReal α

theorem bonferroni_fwer_le ... :
    μ {ω | ∃ i ∈ I₀, BonferroniRejects α (fun j ↦ p j ω) i} ≤ ENNReal.ofReal α
```

`ι` is any finite type of hypotheses and `I₀` is the (unknown) set of true nulls. Only the
null p-values need to be valid; their joint law, and everything about the non-null p-values,
is arbitrary. Because the bound holds for every `I₀`, this is strong control of the FWER. The
level `α` may be any real number (for `α < 0` both procedures reject only p-values `≤ 0`, an
event of probability zero). `holm_fwer_le_real` states the bound as a real probability,
`μ.real {…} ≤ α`, for `α ≥ 0`.

`HolmRejects` describes Holm's procedure without a sorting permutation. Theorem
`holmRejects_iff_stepDownRejects` proves that it agrees with the textbook procedure ("sort
the p-values, reject while `p₍ⱼ₎ ≤ α / (m - j + 1)`, stop at the first failure") for every
sorting order when `α ≥ 0`. The outcome therefore does not depend on how ties are broken. For
`α < 0` the two can differ (a counterexample is in
[LeanStatsTest/Examples.lean](LeanStatsTest/Examples.lean)), which does
not affect the FWER bound.
`exists_monotone_comp_equiv` shows that a sorting order always exists.

### Clopper–Pearson ([LeanStats/ClopperPearson.lean](LeanStats/ClopperPearson.lean))

```lean
noncomputable def cpLower (n : ℕ) (α : ℝ) (x : ℕ) : I :=
  sInf {θ : I | α / 2 ≤ Bin(n, θ).real (Ici x)}      -- P_θ(X ≥ x) ≥ α/2
noncomputable def cpUpper (n : ℕ) (α : ℝ) (x : ℕ) : I :=
  sSup {θ : I | α / 2 ≤ Bin(n, θ).real (Iic x)}      -- P_θ(X ≤ x) ≥ α/2
noncomputable def clopperPearson (n : ℕ) (α : ℝ) (x : ℕ) : Set I :=
  Icc (cpLower n α x) (cpUpper n α x)

theorem binomial_clopperPearson_not_mem_le (n : ℕ) (α : ℝ) (p : I) :
    Bin(n, p) {x | p ∉ clopperPearson n α x} ≤ ENNReal.ofReal α

theorem one_sub_le_binomial_clopperPearson (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (p : I) :
    1 - α ≤ Bin(n, p).real {x | p ∈ clopperPearson n α x}

theorem HasLaw.one_sub_le_clopperPearson (hX : HasLaw X Bin(n, p) P) (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | p ∈ clopperPearson n α (X ω)}
```

`I` is mathlib's `unitInterval` and `Bin(n, θ)` is mathlib's `ProbabilityTheory.binomial`.
The supporting lemmas `binomial_real_Iic` and `binomial_real_Ici` give the tails as the
familiar finite sums. `coe_cpUpper_zero` and `coe_cpLower_self` give the closed forms
`1 - (α/2)^(1/n)` for zero successes and `(α/2)^(1/n)` for `n` successes.
For interior observations, `binomial_real_Ici_cpLower` (`1 ≤ x ≤ n`) and
`binomial_real_Iic_cpUpper` (`x < n`) show that the endpoints solve the textbook equations
`P_θ(X ≥ x) = α/2` and `P_θ(X ≤ x) = α/2` for `0 < α ≤ 2`, and that the tail is strictly
smaller beyond them, and `cpLower_le_cpUpper` shows that the interval is non-empty for
`α ≤ 1`. The upper tail is strictly increasing in `θ` and the lower tail strictly decreasing
(`strictMono_binomial_real_Ici`, `strictAnti_binomial_real_Iic`), so each endpoint is the
unique root of its equation (`binomial_real_Ici_eq_iff`, `binomial_real_Iic_eq_iff`), which is
the textbook definition. [LeanStatsTest/Examples.lean](LeanStatsTest/Examples.lean) checks
concrete values, including
`cpUpper 2 α 1 = √(1 - α/2)` computed from the definition.

The probabilistic core is `measure_setOf_measure_Iic_le`: for any measure on a countable
linear order, `ν {x | ν (Iic x) ≤ t} ≤ t`. In words, the distribution function evaluated at
the observation is super-uniform. It holds without any continuity assumption. The same holds
for any measure on `ℝ` (`measure_setOf_measure_Iic_le_real`), and `measure_cdf_le` states it
as `P(F(X) ≤ t) ≤ t` with mathlib's `cdf`.

### Ville ([LeanStats/Ville.lean](LeanStats/Ville.lean))

```lean
theorem Supermartingale.mul_measure_exists_le [IsFiniteMeasure μ]
    (hM : Supermartingale M 𝒢 μ) (hnonneg : 0 ≤ M) (ε : ℝ≥0) :
    ε * μ {ω | ∃ k, (ε : ℝ) ≤ M k ω} ≤ ENNReal.ofReal (μ[M 0])
```

with a finite-horizon version, a divided form `μ {∃ k, ε ≤ M k} ≤ E[M 0] / ε`, and the
supremum form `ε * μ {ε ≤ sup_k M k} ≤ E[M 0]` (`Supermartingale.mul_measure_le_iSup`, supremum
in `[0, ∞]`), whose event also contains paths that approach `ε` without reaching it.

## Modelling choices

| Choice | Why |
|---|---|
| p-values are real random variables with `μ {p ≤ t} ≤ t` on `[0, 1]` | Standard definition. It covers discrete tests. For measurable `p` it is the usual definition; for non-measurable `p`, `μ` is the outer measure, so the hypothesis and the conclusions are outer-measure bounds and measurability is never needed. |
| Holm is defined sort-free and proved equal to the sorted procedure | The sort-free form makes the FWER proof short. The equivalence theorem shows it is the textbook procedure. |
| The true nulls `I₀` are a fixed `Finset` | This is the frequentist set-up: the truth is fixed and unknown. The theorem holds for every `I₀`. |
| Clopper–Pearson endpoints are the inf/sup of the accepted parameters | Continuity and strict monotonicity of the tail in `θ` make them the unique root of `P_θ(X ≥ x) = α/2` (`P_θ(X ≤ x) = α/2`), which is proved. Neither is needed for coverage. The identification with a Beta quantile is not formalised. |
| Endpoints live in `unitInterval` | `unitInterval` is a complete lattice, so the endpoints always exist with no side conditions. |
| Probabilities are in `ℝ≥0∞` (miss probability) and `ℝ` (coverage) | The `ℝ≥0∞` statement holds for every `α`. The coverage form needs `0 ≤ α`. |

## Building and verification

You need [elan](https://github.com/leanprover/elan). To reproduce the full CI pipeline locally:

```sh
lake exe cache get   # downloads prebuilt mathlib (about 7 GB); never build mathlib from source
lake build --wfail   # builds LeanStats and LeanStatsTest (worked examples + axiom audit)
sh scripts/check_no_sorry.sh
sh scripts/test_check_no_sorry.sh
LEAN_NUM_THREADS=1 lake env leanchecker LeanStats LeanStatsTest   # kernel replay (several minutes)
```

The kernel replay is the only check that catches a declaration added to the environment
without kernel checking, so run it before relying on a change. Setup uses roughly 10 GB of disk
(~7 GB in `.lake` for prebuilt mathlib plus ~3 GB for the Lean toolchain).

The toolchain is pinned in [lean-toolchain](lean-toolchain) (Lean `v4.35.0`) and mathlib in
[lakefile.toml](lakefile.toml) (tag `v4.35.0`, locked in [lake-manifest.json](lake-manifest.json)).

## Upstream mathlib status

**Not yet submitted to mathlib.** All files follow mathlib style and pass
`weak.linter.mathlibStandardSet = true`, and [docs/PR.md](docs/PR.md) plans five incremental PRs
with target files and mathlib renames:

1. **Super-uniform distribution functions** (`Mathlib/MeasureTheory/Measure/Continuity.lean`, `Mathlib/Probability/CDF.lean`)
2. **Binomial tails & Bernstein monotonicity** (`Mathlib/Probability/Distributions/Binomial.lean`, `Mathlib/RingTheory/Polynomial/Bernstein.lean`)
3. **Valid p-values and Holm's procedure** (`Mathlib/Probability/HypothesisTesting/{PValue,Holm}.lean`) — needs a Zulip design thread first
4. **Clopper–Pearson interval** (`Mathlib/Probability/HypothesisTesting/ClopperPearson.lean`, after PRs 1 & 2)
5. **Ville's inequality** (`Mathlib/Probability/Martingale/OptionalStopping.lean`)

## Documents

- [docs/DESIGN.md](docs/DESIGN.md): statements, proof strategies, modelling choices, prior art.
- [docs/PR.md](docs/PR.md): detailed upstreaming plan, target files, and mathlib renames.
- [REPORT.md](REPORT.md): checks, build measurements, limitations.
- [CHANGELOG.md](CHANGELOG.md): release history (`v0.1.0` tagged 2026-11-07).
- [docs/release-notes-0.1.0.md](docs/release-notes-0.1.0.md): notes for the `v0.1.0` release.
- [CONTRIBUTING.md](CONTRIBUTING.md): local checks and proof rules.
- [SECURITY.md](SECURITY.md): soundness-issue reporting policy.
- [CITATION.cff](CITATION.cff): citation metadata.
- [AGENTS.md](AGENTS.md): repository conventions.

## Licence

MIT. See [LICENSE](LICENSE).
