# Symmetric Two-Arm Inscribed Square

A formal proof in Lean 4 using mathlib of a special case of the inscribed square problem (Toeplitz's conjecture).

## Theorem

Let g : ℝ → ℝ be continuous on [0, H], where H > 0, with g(0) = 0 and g(y) > 0 for every y in (0, H). Consider the closed planar curve formed by the two symmetric arms (g(y), y) and (−g(y), y), together with the horizontal segment connecting their upper endpoints at height H. Then this curve contains a nondegenerate inscribed square with four distinct vertices, none of which is the origin. No differentiability, bounded variation, or curvature assumptions are required.

## Formalization

- **File:** `SymmetricSquare.lean`
- **Theorem:** `symmetric_two_arm_inscribed_square`
- **Language:** Lean 4.29.0
- **Library:** mathlib v4.29.0

The proof uses the intermediate value theorem, compactness, and explicit forward and backward iteration arguments.

## Verification

| Check | Result |
|---|---|
| Lean version | 4.29.0 |
| mathlib version | v4.29.0 |
| Proof compilation (`lake build`) | Passed |
| `sorry` declarations | 0 |
| Compilation errors | 0 |
| Compilation warnings | 0 |
| Axiom audit | Passed |

The theorem depends exclusively on the following standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

## Build Instructions

Install Lean and Lake using [elan](https://github.com/leanprover/elan).

Clone this repository, enter its root directory, and run:

```bash
lake build
```

The pinned toolchain and dependency manifest specify the required Lean and mathlib versions.

To download precompiled mathlib dependencies before building:

```bash
lake exe cache get
lake build
```

## Independent Axiom Audit

Create a temporary file named `Audit.lean` containing:

```lean
import SymmetricSquare

#print axioms symmetric_two_arm_inscribed_square
```

Run:

```bash
lake env lean Audit.lean
```

Expected output:

```text
'symmetric_two_arm_inscribed_square' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

This formalization establishes the inscribed square theorem for the specified class of symmetric two-arm curves. The unrestricted inscribed square problem for arbitrary continuous Jordan curves is outside its scope.

## Author

Muhammad Mehran Lone

## Date

25-12-2026

December 25, 2026

## License

This work is licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

*arXiv submission in progress*
