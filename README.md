# Matroid depth, connectivity and sparsity

Computational supplement to *Explicit complexity, connectivity, and sparsity for matroid contraction\*-depth* by Lucas Wolff.

The classification theorems have written proofs in the paper. This archive provides five sets of finite tests and a reproducible Lean check of selected preliminaries from Section 2. It does not prove the complexity classification in Lean, certify the external hypotheses or implement the complete algorithms at scale.

## Run the checks

Use Python 3.14 and Lean 4.36.0 with the standard library and `leanchecker`. Install the toolchain named in [lean-toolchain](lean-toolchain) if needed. From a clean checkout or downloaded source archive, run one of the following commands.

```sh
python3 -B verify.py
python3 -B verify.py --tests-only
python3 -B verify.py --lean-only
```

The first command runs both parts. All three check the files in [SHA256SUMS](SHA256SUMS). The finite checks require only Python's standard library. The Lean replay builds the modules in a temporary directory and runs `leanchecker --fresh -v Foundations`. It checks that the five declarations below depend only on Lean's standard `propext`, `Classical.choice` and `Quot.sound` axioms or a subset thereof.

## Finite examples

The scripts use exact arithmetic. Each must reproduce its [recorded output](expected/) byte for byte.

| Script | What is tested |
| --- | --- |
| [sparse.py](checks/sparse.py) | Row-sparse search and matching. The prefix tests cover 3,003 binary three-row column multisets with up to six labels. |
| [protected.py](checks/protected.py) | Preservation of cut witnesses during nested pruning and lifting on a 162-label example over four prime fields. |
| [witness.py](checks/witness.py) | Restarting and single-pass scans over every label order on two examples. |
| [lift.py](checks/lift.py) | Subdivision, signed estimates, interpolation and small field examples. |
| [interfaces.py](checks/interfaces.py) | Encoding lengths and the basis release and stopping rule on small inputs. |

These are examples and regression checks. Agreement on finite inputs cannot establish correctness on arbitrary instances or asymptotic bounds.

## Lean coverage

[Foundations.lean](lean/Foundations.lean) checks five declarations from the earlier [matroid-depth-lean v1.0.0](https://github.com/LucBefpon/matroid-depth-lean/tree/v1.0.0/lean) supplement. The twenty imported modules are unchanged. The formal representation uses laminar families of descendant sets for depth-decompositions. The correspondence with trees is explained in the [companion paper](https://hexagonmath.org/2612.06121v1).

| Paper | Formal statement in the Depth.Oracle namespace |
| --- | --- |
| Section 2, minor monotonicity | [HasTree.restrict and HasTree.contract](lean/Splitting.lean#L67) preserve a height bound under restriction and contraction. |
| Lemma 2.2, circuit depth | [circuit_bound](lean/CircuitCount.lean#L132) bounds circuit size by two to the height. [circuit_iff](lean/Binary.lean#L145) gives the exact threshold for a circuit. |
| Lemma 2.4, binary split recurrence | [binary_iff](lean/Binary.lean#L83) gives the equivalent threshold test using a bipartition and two complementary contractions. |

AI tools assisted in the research, implementation, testing and preparation of this supplement.
