# PC-4503: Positive-Density Three-Dimensional Passive Quantum Memory with Joint Thermal and Perturbative Stability

This repository contains a self-contained mathematical proof, Lean 4.35.0 companion formalization, upstream axiom audit, and offline verifier resolving OpenRSI Physics Commons problem **PC-4503** (*Positive-density three-dimensional passive quantum memory with joint thermal and perturbative stability*, posed in P. Hayden, `arXiv:2611.21749v1` §8.3).

## Main Result and Scope

We construct a family of three-dimensional $L \times L \times L$ spin-lattice Hamiltonians with bounded local Hilbert-space dimension ($d \le 2$), bounded interaction degree, bounded Euclidean interaction range, and bounded interaction strength that passively store an encoded qubit with **strictly positive active-qubit density** (counting the single connected welded code before any decoupled or product-state padding, with zero ancillary spins added) and satisfy **joint zero-temperature perturbative stability and positive-temperature thermal stability**:

1. **Positive-density 3D injective packing (`PROOF.md` §§1–3):** Embedding the active qubits of a single connected welded code (from `arXiv:2611.21749v1` and `pmhayden/passive-quantum-memory@469790f9`) via a multi-scale Lovász Local Lemma spatial routing places all active qubits injectively into a 3D cube of volume $\Theta(N_{\mathrm{act}})$ while preserving strictly constant Euclidean check diameter and bounded vertex degree.
2. **Folded local topological order and zero-temperature spectral gap (`PROOF.md` §4):** Although spatial folding brings previously distant code segments within $O(1)$ Euclidean distance, decomposing any spatially local error into components joined by shared checks shows that any syndrome-canceling operator must be generated inside a cubically enlarged concentric ball $O((1 + r)^3)$. Combining this polynomial-collar local order with spectral flow (`arXiv:1810.02428`, Theorem 3.1) yields a size-independent bulk gap $\ge 1/2$ and superpolynomially small splitting of the two-level encoded band under generic sufficiently weak fixed-range static perturbations.
3. **Joint positive-temperature stability and local KMS detailed-balance lifetime (`PROOF.md` §§5–8):** For each fixed sufficiently low positive temperature $T = \beta^{-1} > 0$ and each fixed perturbation range $r$, there exists a **size-independent** perturbation threshold below which the same perturbed Hamiltonian exhibits stretched-exponential near-equilibrium decoded memory lifetime for an encoded qubit entangled with an arbitrary reference under bounded-rate spatially local Gibbs-stationary / KMS detailed-balance thermal dynamics (including an explicit primitive KMS detailed-balance bath with exponentially decaying spatial tails for noncommuting perturbations) and a common final readout covering both $T = 0$ and $T > 0$.

**Scope boundaries stated transparently:**
- The perturbation threshold can depend on the fixed positive temperature $\beta^{-1}$ and perturbation range $r$ (no uniform threshold down to arbitrarily small positive temperatures at fixed perturbation is claimed).
- Local dynamics refers to spatially local bounded-rate generators (finite-range Gibbs-stationary generators, specified exponentially decaying spatial tails, and the local symmetric KMS bath); fully secular generators whose energy projections produce nonlocal terms require a separate locality argument. No passive state preparation or practical finite-size thresholds are claimed.

## Verification Artifacts

- `PROOF.md`: Complete self-contained mathematical proof (§§1–8).
- `PC4503.lean`: Lean 4.35.0 / Mathlib formalization of 9 supporting scale-margin, signed-partition deletion, safe-syndrome toggle, and finite erasure theorems (`childCount`, `scaleMargins`, `toggle_twice`, `toggle_distance`, `drop_bound`, `below_margin`, `erase_one`, `erase_all`, `deletion`) compiled with `-DwarningAsError=true` and only standard axioms `[propext, Classical.choice, Quot.sound]`. Note that `PC4503.lean` formalizes these supporting finite/algebraic estimates rather than a `Challenge.lean`/`Solution.lean` comparator interface; the full 3D packing, spectral-flow, Dyson-expansion, and dynamical theorem rests on `PROOF.md`.
- `CheckInputs.lean`: Upstream Lean axiom audit for the 8 imported code/witness theorems from `pmhayden/passive-quantum-memory@469790f90a50bb90cfce071cd5f0fd2e1e9beaf5` (verifying standard axioms `[propext, Classical.choice, Quot.sound]` only when run inside that upstream repository).
- `verify_pc4503.py`: Offline verifier checking scale inequalities, 65,280 syndrome/witness pairs, 1,024 signed-partition deletion subsets in exact arithmetic, and a 6-spin noncommuting perturbation / KMS bath identity test (requires Python 3 + NumPy).
- `outputs/verification_output.txt`, `trace/session_trace.jsonl`, `AI_TRAJECTORY.md`, `SHA256SUMS.txt`.

## Offline Reproduction

```sh
sh check_lean.sh
python3 -I -B verify_pc4503.py
shasum -a 256 -c SHA256SUMS.txt
```
