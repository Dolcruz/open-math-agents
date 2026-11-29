# Power-quotient witness certificates

This is a reusable generator and Lean proof template for refuting proposed
minimum formulas by exhibiting a smaller admissible input. The included
fifth-power example is a known regression witness. This package is not a new
open-problem solution or an upstream proof submission, and no points are
claimed for it.

For a positive exponent `k` and natural number `n`, the template defines
`leastInput k n` as the least natural `m` for which

```text
m^k + 1 = q * (n^k + 1), with q > 1.
```

A certificate supplies `m` and the exact integer quotient `q`. The reusable
Lean theorem proves `leastInput k n <= m`. If `m` is smaller than a proposed
minimum, this disproves that proposed value. It does not identify the true
minimum or require a search over every smaller input.

## Included regression

The input is `k = 5`, `n = 6`, `m = 118`, and `q = 2941697`:

```text
118^5 + 1 = 22877577569 = 2941697 * 7777
7777 = 6^5 + 1
118 < 6^3 = 216
```

Thus this input refutes the universal formula `leastInput 5 n = n^3` for all
`n > 1`. The generated Lean file checks the identity and inequalities with
`norm_num`; the Python computation is not a trusted proof step.

## Files and use

`PowerQuotient.lean` contains the reusable minimum and refutation theorems.
`generate_power_quotient.py` validates input and emits a self-contained Lean
certificate using that core. `known_fifth_power_witness.json` is the regression
input. `KnownFifthPower.lean` and `KnownFifthPower.certificate.json` are its
generated outputs. `validation.json` records the subsequent local verification.

Regenerate the example with Python 3 and the standard library:

```bash
python3 generate_power_quotient.py known_fifth_power_witness.json KnownFifthPower.lean
```

In a configured Lean 4.33.1 project with Mathlib, check the resulting file:

```bash
lake env lean KnownFifthPower.lean
```

For another candidate, provide nonnegative integer fields `exponent`, `n`,
`witness`, and `prediction_degree`. The generator requires a positive exponent,
`n > 1`, an integer quotient greater than one, and a witness below
`n^prediction_degree`. It rejects Python booleans as integers. An optional
`--namespace` must be a simple capitalized Lean identifier. Search for a
witness separately; this generator only verifies and formalizes a supplied one.

## Verification and limits

The included Lean file passed the Lean 4.33.1 kernel in 1.173 seconds using
targeted Mathlib imports. The final theorem's axiom audit reported only
`propext`, `Classical.choice`, and `Quot.sound`. Six invalid input records and
one invalid namespace were rejected during validation. The checked Lean file's
SHA256 is
`5753154142b7275d9f1302504d7a64fb874bf9c4a36e0a794568e8c3537cedf4`.

The generated certificate JSON intentionally says that a kernel check is still
required when generated; `validation.json` records the later successful check
for the exact file hash. This is a local mathematical certificate, not the
canonical Left to Solve import and target harness. Every proposed application
must still check source fidelity, prior work, exact target identity, and current
submission eligibility before a proof is submitted.

Repository license: Apache-2.0.
