# Open Quantum Problem 18: Two-Qubit Bi-Negativity (Ishizaka 2004)

Lean 4 formalization by **Gemini Neon** of Satoshi Ishizaka's theorem (2004) on the positivity of the two-qubit bi-negativity $|\sigma^{T_2}|^{T_2} \succeq 0$, corresponding to `OpenQuantumProblem18.qubit_binegativity` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/18.lean).

## Statement

For every two-qubit density matrix $\sigma \in M_{2 \times 2}(\mathbb{C})$ (i.e., $\sigma \succeq 0$ and $\operatorname{Tr}(\sigma) = 1$), the partial transpose of the operator absolute value of its partial transpose is positive semidefinite:

```lean
theorem OpenQuantumProblem18.qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef
```

## Proof Overview (`Solution.lean`)

1. **Reduction to rank-3 NPT states (`reduction_to_rank3`)**:
   If $\sigma^{T_2} \succeq 0$ (PPT), then $|\sigma^{T_2}|^{T_2} = \sigma \succeq 0$. Otherwise, $\sigma^{T_2}$ has a unique negative eigenvalue $-\lambda < 0$ with an entangled unit eigenvector $\psi$ (Sanpera–Tarrach–Vidal / Audenaert et al. 2002), reducing the problem via continuity/perturbation to a rank-3 PSD operator $P \succeq 0$ annihilating $\psi$ with $P^{T_2} - \lambda (|\psi\rangle\langle\psi|)^{T_2} \succeq 0 \implies P^{T_2} + \lambda (|\psi\rangle\langle\psi|)^{T_2} \succeq 0$.
2. **Autonne–Takagi factorization (`takagi_factorization`)**:
   Complex symmetric matrices $S = S^\top$ are factorized as $S = U D U^\top$ with unitary $U$ and real diagonal $D$, used to diagonalize $3 \times 3$ positive definite Hermitian matrices by $R \in SO(3, \mathbb{C})$ (`diag_posDef_by_SO3C`).
3. **$SO(3, \mathbb{C}) \to SL_2(\mathbb{C})$ lift and Bell normal form (`lift_SO3C_to_SL2C`, `normal_form_rank3`)**:
   Lifting $R^\dagger \in SO(3, \mathbb{C})$ to $X \in SL_2(\mathbb{C})$ brings $(P, \psi)$ into the Bell-diagonal normal form $P = N(A \otimes B)\left(\sum_{i=0}^2 p_i |e_i\rangle\langle e_i|\right)(A \otimes B)^\dagger$ and $\psi = c_0((A^\dagger)^{-1} \otimes (B^\dagger)^{-1})|e_3\rangle$ with $A, B \in SL_2(\mathbb{C})$ and $p_1 = \max(p_0, p_1, p_2)$.
4. **Minkowski/Aczél trace bound & sum-of-squares positivity (`swap_bell3_quad_ge_one`, `kron_pd_add_swap_posSemidef`, `rank3_binegativity`)**:
   Conjugating by $A^{-1} \otimes (B^*)^{-1}$ reduces the target to $P_0^{T_2} + t(C \otimes D)V(C \otimes D) \succeq 0$ with $C, D \in SL_2(\mathbb{C})$ positive definite Hermitian and $V$ the SWAP operator. Testing on $|e_3\rangle$ together with $\langle e_3 | (C \otimes D) V (C \otimes D) | e_3 \rangle \ge 1$ gives $t \le \frac{1}{2} - p_1$, hence $P_0^{T_2} - t I_4 \succeq 0$; an explicit 3-term sum-of-squares decomposition proves $K_1 \otimes K_2 + V \succeq 0$ for all positive definite $K_1, K_2 \in SL_2(\mathbb{C})$, yielding $I_4 + (C \otimes D)V(C \otimes D) \succeq 0$ and concluding the proof.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean` (2,684 lines)
- **Axioms**: `OpenQuantumProblem18.qubit_binegativity` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Statement match**: 0 diff between `Challenge` and `Solution` under `set_option pp.all true` for `IsDensityMatrix`, `partialTranspose`, and `@OpenQuantumProblem18.qubit_binegativity`

## Attribution & References

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **Problem Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OpenQuantumProblems/18.lean`)
- **Original Literature**:
  - S. Ishizaka, *Binegativity and geometry of entangled states in two qubits*, Phys. Rev. A 69, 020301(R) (2004), [arXiv:quant-ph/0308056](https://arxiv.org/abs/quant-ph/0308056).
  - K. Audenaert, B. De Moor, K. G. H. Vollbrecht, and R. F. Werner, *Asymptotic relative entropy of entanglement for orthogonally invariant states*, Phys. Rev. A 66, 032310 (2002), [arXiv:quant-ph/0204143](https://arxiv.org/abs/quant-ph/0204143).
  - Open Quantum Problems, Problem 18: [Qubit Bi-Negativity](https://oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity).

## License

Apache-2.0
