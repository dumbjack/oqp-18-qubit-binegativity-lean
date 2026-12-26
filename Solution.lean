/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-! ### Part 1: Basic properties of partial transpose and Hermitian quadratic forms -/

private lemma partialTranspose_partialTranspose (X : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  simp [partialTranspose]

private lemma isHermitian_partialTranspose {X : Matrix (n × m) (n × m) ℂ}
    (hX : X.IsHermitian) : (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simpa [partialTranspose] using hX.apply (i.1, j.2) (j.1, i.2)

private lemma partialTranspose_add (X Y : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (X + Y) = partialTranspose X + partialTranspose Y := by
  ext i j; rfl

private lemma partialTranspose_sub (X Y : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (X - Y) = partialTranspose X - partialTranspose Y := by
  ext i j; rfl

private lemma partialTranspose_smul (c : ℂ) (X : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (c • X) = c • partialTranspose X := by
  ext i j; rfl

private lemma partialTranspose_one [DecidableEq n] [DecidableEq m] :
    partialTranspose (1 : Matrix (n × m) (n × m) ℂ) = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [partialTranspose, Matrix.one_apply, Prod.mk.injEq, eq_comm]

private lemma herm_quad_im_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (v : ι → ℂ) : (star v ⬝ᵥ A.mulVec v).im = 0 := by
  have h : star (star v ⬝ᵥ A.mulVec v) = star v ⬝ᵥ A.mulVec v := by
    calc star (star v ⬝ᵥ A.mulVec v)
        = star (A.mulVec v) ⬝ᵥ v := by
            simp [dotProduct, mul_comm]
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* A) ⬝ᵥ v := by rw [hA.eq]
      _ = star v ⬝ᵥ A.mulVec v := (Matrix.dotProduct_mulVec (star v) A v).symm
  simpa [Complex.conj_eq_iff_im] using h

private lemma posSemidef_of_herm_re_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hre : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ A.mulVec v).re) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v => ?_
  rw [Complex.le_def]
  exact ⟨hre v, (herm_quad_im_zero hA v).symm⟩

private lemma posSemidef_re_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (v : ι → ℂ) : 0 ≤ (star v ⬝ᵥ A.mulVec v).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  exact (Complex.le_def.mp h).1

/-- Product vector $a \otimes b$ on `Fin 2 × Fin 2`. -/
private def kronVec (a b : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ :=
  fun p => a p.1 * b p.2

/-- Matricization of a two-qubit vector `w : Fin 2 × Fin 2 → ℂ` as a $2 \times 2$ matrix. -/
private def toMat2 (w : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => w (i, j)

private lemma partialTranspose_quad_kronVec (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b : Fin 2 → ℂ) :
    star (kronVec a b) ⬝ᵥ (partialTranspose X).mulVec (kronVec a b) =
      star (kronVec a (star b)) ⬝ᵥ X.mulVec (kronVec a (star b)) := by
  simp only [dotProduct, Matrix.mulVec, partialTranspose, kronVec, Pi.star_apply,
    star_mul', RCLike.star_def, starRingEnd_self_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

private lemma posSemidef_partialTranspose_kronVec_nonneg
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.PosSemidef)
    (a b : Fin 2 → ℂ) :
    0 ≤ (star (kronVec a b) ⬝ᵥ (partialTranspose σ).mulVec (kronVec a b)).re := by
  rw [partialTranspose_quad_kronVec]
  exact posSemidef_re_nonneg hσ (kronVec a (star b))

/-! ### Part 2: Rank-1 vectors, at most one negative eigenvalue, and spectral decomposition -/

private lemma exists_kronVec_of_det_eq_zero (w : Fin 2 × Fin 2 → ℂ)
    (hdet : (toMat2 w).det = 0) : ∃ a b : Fin 2 → ℂ, w = kronVec a b := by
  rw [Matrix.det_fin_two] at hdet
  simp only [toMat2] at hdet
  by_cases h00 : w (0, 0) = 0
  · rw [h00, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
    rcases hdet with h01 | h10
    · refine ⟨![0, 1], ![w (1, 0), w (1, 1)], ?_⟩
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [kronVec, h00, h01]
    · refine ⟨![w (0, 1), w (1, 1)], ![0, 1], ?_⟩
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [kronVec, h00, h10]
  · refine ⟨![1, w (1, 0) / w (0, 0)], ![w (0, 0), w (0, 1)], ?_⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simp [kronVec]
    · simp [kronVec]
    · simp only [kronVec, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [h00]
    · simp only [kronVec, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h11 : w (0, 0) * w (1, 1) = w (0, 1) * w (1, 0) := sub_eq_zero.mp hdet
      field_simp [h00]
      linear_combination h11

private lemma exists_nonzero_lincomb_det_zero (u v : Fin 2 × Fin 2 → ℂ) :
    ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ (toMat2 (c₁ • u + c₂ • v)).det = 0 := by
  by_cases hv : (toMat2 v).det = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    simpa using hv
  · set a : ℂ := (toMat2 v).det
    set b : ℂ := u (0, 0) * v (1, 1) + v (0, 0) * u (1, 1) -
                 u (0, 1) * v (1, 0) - v (0, 1) * u (1, 0)
    set c : ℂ := (toMat2 u).det
    have ha : a ≠ 0 := hv
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (by norm_num : 0 < 2)
    set z : ℂ := (-b + δ) / (2 * a)
    refine ⟨1, z, Or.inl one_ne_zero, ?_⟩
    rw [Matrix.det_fin_two]
    simp only [toMat2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    have hpoly : a * z ^ 2 + b * z + c = 0 := by
      have h2a : (2 : ℂ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
      have hmul : (2 * a) ^ 2 * (a * z ^ 2 + b * z + c) = a * (δ ^ 2 - (b ^ 2 - 4 * a * c)) := by
        dsimp only [z]
        field_simp [h2a]
        ring
      rw [hδ, sub_self, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2a)
    have hdet_eq : (u (0, 0) + z * v (0, 0)) * (u (1, 1) + z * v (1, 1)) -
        (u (0, 1) + z * v (0, 1)) * (u (1, 0) + z * v (1, 0)) =
        a * z ^ 2 + b * z + c := by
      dsimp only [a, b, c]
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [toMat2]
      ring
    rw [hdet_eq, hpoly]

/-! ### Part 3: Regularization $(I - |\psi\rangle\langle\psi|)^{T_2} \succeq 0$ -/

private lemma partialTranspose_one_sub_proj_posSemidef (ψ : Fin 2 × Fin 2 → ℂ)
    (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1) :
    (partialTranspose (1 - Matrix.vecMulVec ψ (star ψ))).PosSemidef := by
  have hH : (partialTranspose (1 - Matrix.vecMulVec ψ (star ψ))).IsHermitian := by
    apply isHermitian_partialTranspose
    have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).IsHermitian :=
      Matrix.isHermitian_one
    have h2 : (Matrix.vecMulVec ψ (star ψ)).IsHermitian := by
      ext i j
      simp [Matrix.vecMulVec, mul_comm]
    exact h1.sub h2
  refine posSemidef_of_herm_re_nonneg hH fun v => ?_
  set A : Fin 2 → Fin 2 → ℂ := fun i₂ j₂ => ∑ i₁ : Fin 2, star (v (i₁, i₂)) * ψ (i₁, j₂)
  have hquad : star v ⬝ᵥ (partialTranspose (1 - Matrix.vecMulVec ψ (star ψ))).mulVec v =
      (∑ p : Fin 2 × Fin 2, ((‖v p‖ ^ 2 : ℝ) : ℂ)) -
      ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, A i₂ j₂ * star (A j₂ i₂) := by
    have hnorm : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.conj_mul']; push_cast; rfl
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [dotProduct, Matrix.mulVec, partialTranspose, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Fintype.sum_prod_type, A]
    simp only [Fin.sum_univ_two, Prod.mk.injEq, h01, h10, and_true, and_false,
      ite_true, ite_false, map_add, map_mul, starRingEnd_self_apply]
    simp only [← hnorm]
    ring
  rw [hquad, Complex.sub_re, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [sub_nonneg]
  have h1 : (∑ i₂ : Fin 2, ∑ j₂ : Fin 2, A i₂ j₂ * star (A j₂ i₂)).re ≤
      ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, ‖A i₂ j₂‖ ^ 2 := by
    rw [Complex.re_sum]
    have hstep : ∀ i₂ j₂ : Fin 2,
        (A i₂ j₂ * star (A j₂ i₂)).re ≤ (‖A i₂ j₂‖ ^ 2 + ‖A j₂ i₂‖ ^ 2) / 2 := fun i₂ j₂ => by
      have hre : (A i₂ j₂ * star (A j₂ i₂)).re ≤ ‖A i₂ j₂ * star (A j₂ i₂)‖ :=
        Complex.re_le_norm _
      rw [norm_mul, norm_star] at hre
      nlinarith [sq_nonneg (‖A i₂ j₂‖ - ‖A j₂ i₂‖)]
    calc ∑ i₂ : Fin 2, (∑ j₂ : Fin 2, A i₂ j₂ * star (A j₂ i₂)).re
        = ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, (A i₂ j₂ * star (A j₂ i₂)).re := by
            refine Finset.sum_congr rfl fun i₂ _ => Complex.re_sum _ _
      _ ≤ ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, (‖A i₂ j₂‖ ^ 2 + ‖A j₂ i₂‖ ^ 2) / 2 := by
            gcongr with i₂ _ j₂ _; exact hstep i₂ j₂
      _ = ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, ‖A i₂ j₂‖ ^ 2 := by
            simp only [Fin.sum_univ_two]; ring
  have h2 : ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, ‖A i₂ j₂‖ ^ 2 ≤
      (∑ p : Fin 2 × Fin 2, ‖v p‖ ^ 2) * (∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2) := by
    have hcs : ∀ i₂ j₂ : Fin 2, ‖A i₂ j₂‖ ^ 2 ≤
        (∑ i₁ : Fin 2, ‖v (i₁, i₂)‖ ^ 2) * (∑ i₁ : Fin 2, ‖ψ (i₁, j₂)‖ ^ 2) := fun i₂ j₂ => by
      have htri : ‖A i₂ j₂‖ ≤ ∑ i₁ : Fin 2, ‖v (i₁, i₂)‖ * ‖ψ (i₁, j₂)‖ := by
        calc ‖A i₂ j₂‖ ≤ ∑ i₁ : Fin 2, ‖star (v (i₁, i₂)) * ψ (i₁, j₂)‖ := norm_sum_le _ _
          _ = ∑ i₁ : Fin 2, ‖v (i₁, i₂)‖ * ‖ψ (i₁, j₂)‖ := by
              simp [RCLike.star_def]
      have hsq : (∑ i₁ : Fin 2, ‖v (i₁, i₂)‖ * ‖ψ (i₁, j₂)‖) ^ 2 ≤
          (∑ i₁ : Fin 2, ‖v (i₁, i₂)‖ ^ 2) * (∑ i₁ : Fin 2, ‖ψ (i₁, j₂)‖ ^ 2) := by
        simp only [Fin.sum_univ_two]
        nlinarith [sq_nonneg (‖v (0, i₂)‖ * ‖ψ (1, j₂)‖ - ‖v (1, i₂)‖ * ‖ψ (0, j₂)‖)]
      nlinarith [norm_nonneg (A i₂ j₂)]
    calc ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, ‖A i₂ j₂‖ ^ 2
        ≤ ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
            (∑ i₁ : Fin 2, ‖v (i₁, i₂)‖ ^ 2) * (∑ i₁ : Fin 2, ‖ψ (i₁, j₂)‖ ^ 2) := by
            gcongr with i₂ _ j₂ _; exact hcs i₂ j₂
      _ = (∑ p : Fin 2 × Fin 2, ‖v p‖ ^ 2) * (∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2) := by
            simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  rw [hψ, mul_one] at h2
  linarith

/-! ### Spectral reduction to the rank-3 positive part case -/

private lemma conjStarAlgAut_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i₀ : ι) :
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ)) hA.eigenvectorUnitary)
      (Matrix.diagonal (Pi.single i₀ (1 : ℂ))) =
    Matrix.vecMulVec (hA.eigenvectorBasis i₀).ofLp (star (hA.eigenvectorBasis i₀).ofLp) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  change U * Matrix.diagonal (Pi.single i₀ (1 : ℂ)) * Uᴴ = _
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
  have hcol : ∀ k, U k i₀ = (hA.eigenvectorBasis i₀).ofLp k := fun k => by
    have h := congr_fun (hA.eigenvectorUnitary_mulVec i₀) k
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  simp only [ite_mul, zero_mul, Finset.mem_univ, ↓reduceIte,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hcol]

private lemma reduction_to_rank3
    (hmain : ∀ (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (ψ : Fin 2 × Fin 2 → ℂ) (lam : ℝ),
      P.PosSemidef → P.mulVec ψ = 0 →
      (∀ v : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ v = 0 → v ≠ 0 → 0 < (star v ⬝ᵥ P.mulVec v).re) →
      ∑ p, ‖ψ p‖ ^ 2 = 1 → (toMat2 ψ).det ≠ 0 → 0 < lam →
      (partialTranspose P - (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef →
      (partialTranspose P + (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef)
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.PosSemidef) :
    (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  set X := partialTranspose σ
  have hX : X.IsHermitian := isHermitian_partialTranspose hσ.isHermitian
  by_cases hnonneg : ∀ i, 0 ≤ hX.eigenvalues i
  · -- PPT case: |X| = X, so |X|^{T₂} = σ ⪰ 0
    have hcfc : cfc (fun x : ℝ => |x|) X = X := by
      rw [hX.cfc_eq, Matrix.IsHermitian.cfc]
      conv_rhs => rw [hX.spectral_theorem]
      congr 2
      ext i
      simp [Function.comp, abs_of_nonneg (hnonneg i)]
    rw [hcfc]
    simpa [X, partialTranspose_partialTranspose] using hσ
  · push Not at hnonneg
    obtain ⟨i₀, hi₀⟩ := hnonneg
    -- Show i₀ is the unique negative eigenvalue
    have huniq : ∀ i, i ≠ i₀ → 0 ≤ hX.eigenvalues i := by
      intro i hi
      by_contra hneg
      push Not at hneg
      let u := (hX.eigenvectorBasis i₀).ofLp
      let v := (hX.eigenvectorBasis i).ofLp
      obtain ⟨c₁, c₂, hne, hdet⟩ := exists_nonzero_lincomb_det_zero u v
      obtain ⟨a, b, hab⟩ := exists_kronVec_of_det_eq_zero (c₁ • u + c₂ • v) hdet
      have hge : 0 ≤ (star (c₁ • u + c₂ • v) ⬝ᵥ X.mulVec (c₁ • u + c₂ • v)).re := by
        rw [hab]
        exact posSemidef_partialTranspose_kronVec_nonneg hσ a b
      have huX : X.mulVec u = (hX.eigenvalues i₀ : ℂ) • u := by
        simpa [u, RCLike.real_smul_eq_coe_smul] using hX.mulVec_eigenvectorBasis i₀
      have hvX : X.mulVec v = (hX.eigenvalues i : ℂ) • v := by
        simpa [v, RCLike.real_smul_eq_coe_smul] using hX.mulVec_eigenvectorBasis i
      have hon := hX.eigenvectorBasis.orthonormal
      have huu : star u ⬝ᵥ u = 1 := by
        have := hon.1 i₀
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
        have hsum : star u ⬝ᵥ u = ∑ p, ((‖u p‖ ^ 2 : ℝ) : ℂ) := by
          simp [dotProduct, Complex.conj_mul']
        rw [hsum, ← Complex.ofReal_sum]
        exact_mod_cast this
      have hvv : star v ⬝ᵥ v = 1 := by
        have := hon.1 i
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
        have hsum : star v ⬝ᵥ v = ∑ p, ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
          simp [dotProduct, Complex.conj_mul']
        rw [hsum, ← Complex.ofReal_sum]
        exact_mod_cast this
      have huv : star u ⬝ᵥ v = 0 := by
        have := hon.2 hi.symm
        simpa [EuclideanSpace.inner_eq_star_dotProduct, u, v, dotProduct, mul_comm] using this
      have hvu : star v ⬝ᵥ u = 0 := by
        have := hon.2 hi
        simpa [EuclideanSpace.inner_eq_star_dotProduct, u, v, dotProduct, mul_comm] using this
      have hcalc : star (c₁ • u + c₂ • v) ⬝ᵥ X.mulVec (c₁ • u + c₂ • v) =
          (hX.eigenvalues i₀ : ℂ) * ((‖c₁‖ ^ 2 : ℝ) : ℂ) +
          (hX.eigenvalues i : ℂ) * ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, huX, hvX,
          star_add, star_smul, star_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          huu, hvv, huv, hvu]
        have hc1 : (starRingEnd ℂ) c₁ * c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul']; push_cast; rfl
        have hc2 : (starRingEnd ℂ) c₂ * c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul']; push_cast; rfl
        simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, RCLike.star_def]
        rw [← hc1, ← hc2]
        ring
      rw [hcalc, Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re] at hge
      rcases hne with hc₁ | hc₂
      · have h1 : 0 < ‖c₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₁)
        have h2 : 0 ≤ ‖c₂‖ ^ 2 := sq_nonneg _
        nlinarith
      · have h1 : 0 ≤ ‖c₁‖ ^ 2 := sq_nonneg _
        have h2 : 0 < ‖c₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₂)
        nlinarith
    -- Set lam, ψ, P
    set lam : ℝ := - hX.eigenvalues i₀
    have hlam : 0 < lam := neg_pos.mpr hi₀
    set ψ : Fin 2 × Fin 2 → ℂ := (hX.eigenvectorBasis i₀).ofLp
    have hψ_norm : ∑ p, ‖ψ p‖ ^ 2 = 1 := by
      have := hX.eigenvectorBasis.orthonormal.1 i₀
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      exact this
    have hψ_dot : star ψ ⬝ᵥ ψ = 1 := by
      have hsum : star ψ ⬝ᵥ ψ = ∑ p, ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.conj_mul']
      rw [hsum, ← Complex.ofReal_sum]
      exact_mod_cast hψ_norm
    have hXψ : X.mulVec ψ = (-(lam : ℂ)) • ψ := by
      have := hX.mulVec_eigenvectorBasis i₀
      simpa [ψ, lam, RCLike.real_smul_eq_coe_smul] using this
    have hψ_ent : (toMat2 ψ).det ≠ 0 := by
      intro hdet
      obtain ⟨a, b, hab⟩ := exists_kronVec_of_det_eq_zero ψ hdet
      have hge : 0 ≤ (star ψ ⬝ᵥ X.mulVec ψ).re := by
        rw [hab]
        exact posSemidef_partialTranspose_kronVec_nonneg hσ a b
      rw [hXψ, dotProduct_smul, hψ_dot, smul_eq_mul, mul_one, Complex.neg_re,
        Complex.ofReal_re] at hge
      linarith
    set P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      X + (lam : ℂ) • Matrix.vecMulVec ψ (star ψ)
    have hP_eq : P = ((Unitary.conjStarAlgAut ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        hX.eigenvectorUnitary)
        (Matrix.diagonal (fun i => ((if i = i₀ then (0 : ℝ) else hX.eigenvalues i) : ℂ))) := by
      let φ := (Unitary.conjStarAlgAut ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        hX.eigenvectorUnitary
      have h1 : P = φ (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) +
          (lam : ℂ) • φ (Matrix.diagonal (Pi.single i₀ (1 : ℂ))) := by
        show X + (lam : ℂ) • Matrix.vecMulVec ψ (star ψ) = _
        rw [← hX.spectral_theorem, conjStarAlgAut_diagonal_single hX i₀]
      rw [h1, ← map_smul, ← map_add]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = i₀
        · subst ha
          simp [lam]
        · simp [ha]
      · simp [hab]
    have hP : P.PosSemidef := by
      rw [hP_eq]
      let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := hX.eigenvectorUnitary
      change (U * Matrix.diagonal (fun i => ((if i = i₀ then (0 : ℝ) else hX.eigenvalues i) : ℂ)) * Uᴴ).PosSemidef
      apply Matrix.PosSemidef.mul_mul_conjTranspose_same
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases hi : i = i₀
      · simp [hi]
      · simp only [hi, ↓reduceIte, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, Complex.zero_im, and_true]
        exact huniq i hi
    have hPψ : P.mulVec ψ = 0 := by
      simp [P, Matrix.add_mulVec, Matrix.smul_mulVec, hXψ,
        Matrix.vecMulVec_mulVec, hψ_dot]
    have hcfc : cfc (fun x : ℝ => |x|) X = P + (lam : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
      rw [hX.cfc_eq, Matrix.IsHermitian.cfc, hP_eq, ← conjStarAlgAut_diagonal_single hX i₀,
        ← map_smul, ← map_add]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = i₀
        · subst ha
          simp [lam, abs_of_neg hi₀]
        · simp [ha, abs_of_nonneg (huniq a ha)]
      · simp [hab]
    rw [hcfc, partialTranspose_add, partialTranspose_smul]
    -- Apply ε-regularization to reduce to strict positivity on ψ⊥
    have hB_herm : (partialTranspose P +
        (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).IsHermitian := by
      apply (isHermitian_partialTranspose hP.isHermitian).add
      have hproj : (Matrix.vecMulVec ψ (star ψ)).IsHermitian := by
        ext i j; simp [Matrix.vecMulVec, mul_comm]
      have hpt := isHermitian_partialTranspose hproj
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hpt.eq]
      simp
    refine posSemidef_of_herm_re_nonneg hB_herm fun v => ?_
    -- Show ∀ ε > 0, 0 ≤ ⟨v, (P_ε^{T₂} + λ W) v⟩ = ⟨v, B v⟩ + ε ⟨v, (1 - W) v⟩
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        0 ≤ (star v ⬝ᵥ (partialTranspose P +
              (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v).re +
            ε * (star v ⬝ᵥ (partialTranspose (1 - Matrix.vecMulVec ψ (star ψ))).mulVec v).re := by
      intro ε hε
      set Q := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Matrix.vecMulVec ψ (star ψ)
      set Pε := P + (ε : ℂ) • Q
      have hεc : (0 : ℂ) ≤ (ε : ℂ) := by
        rw [Complex.le_def]; exact ⟨hε.le, rfl⟩
      have hQ_psd : Q.PosSemidef := by
        have hQ_herm : Q.IsHermitian := by
          have h2 : (Matrix.vecMulVec ψ (star ψ)).IsHermitian := by
            ext i j; simp [Matrix.vecMulVec, mul_comm]
          exact Matrix.isHermitian_one.sub h2
        refine posSemidef_of_herm_re_nonneg hQ_herm fun w => ?_
        have hcalc : star w ⬝ᵥ Q.mulVec w =
            ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) - ((‖star ψ ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
            dotProduct_sub, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          have h1 : star w ⬝ᵥ w = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
            simp [dotProduct, Complex.conj_mul']
          have h2 : (star w ⬝ᵥ ψ) * (star ψ ⬝ᵥ w) = ((‖star ψ ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
            have hconj : star w ⬝ᵥ ψ = (starRingEnd ℂ) (star ψ ⬝ᵥ w) := by
              simp [dotProduct, mul_comm]
            rw [hconj, Complex.conj_mul']; push_cast; rfl
          rw [h1, h2]
        rw [hcalc, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, sub_nonneg]
        -- Cauchy-Schwarz: ‖star ψ ⬝ᵥ w‖^2 ≤ (∑ ‖ψ‖^2)(∑ ‖w‖^2) = ∑ ‖w‖^2
        have htri : ‖star ψ ⬝ᵥ w‖ ≤ ∑ p, ‖ψ p‖ * ‖w p‖ := by
          calc ‖star ψ ⬝ᵥ w‖ ≤ ∑ p, ‖star (ψ p) * w p‖ := norm_sum_le _ _
            _ = ∑ p, ‖ψ p‖ * ‖w p‖ := by simp [RCLike.star_def]
        have hcs : (∑ p : Fin 2 × Fin 2, ‖ψ p‖ * ‖w p‖) ^ 2 ≤
            (∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2) * (∑ p : Fin 2 × Fin 2, ‖w p‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        rw [hψ_norm, one_mul] at hcs
        nlinarith [norm_nonneg (star ψ ⬝ᵥ w)]
      have hPε : Pε.PosSemidef := hP.add (hQ_psd.smul hεc)
      have hQψ : Q.mulVec ψ = 0 := by
        simp [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hψ_dot]
      have hPεψ : Pε.mulVec ψ = 0 := by
        simp [Pε, Matrix.add_mulVec, Matrix.smul_mulVec, hPψ, hQψ]
      have hPεpos : ∀ w : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ w = 0 → w ≠ 0 →
          0 < (star w ⬝ᵥ Pε.mulVec w).re := by
        intro w hperp hw
        have hPw : 0 ≤ (star w ⬝ᵥ P.mulVec w).re := posSemidef_re_nonneg hP w
        have hQw : star w ⬝ᵥ Q.mulVec w = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
            hperp, MulOpposite.op_zero, zero_smul, sub_zero]
          simp [dotProduct, Complex.conj_mul']
        have hnorm_pos : 0 < ∑ p, ‖w p‖ ^ 2 := by
          obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := by
            by_contra hall; push Not at hall; exact hw (funext hall)
          exact Finset.sum_pos' (fun q _ => sq_nonneg _) ⟨p, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hp)⟩
        have hcalc : (star w ⬝ᵥ Pε.mulVec w).re =
            (star w ⬝ᵥ P.mulVec w).re + ε * ∑ p, ‖w p‖ ^ 2 := by
          simp only [Pε, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, hQw, Complex.add_re, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [hcalc]
        nlinarith
      have hQ_pt_psd : (partialTranspose Q).PosSemidef :=
        partialTranspose_one_sub_proj_posSemidef ψ hψ_norm
      have hσε : (partialTranspose Pε -
          (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef := by
        have heq : partialTranspose Pε -
            (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
            σ + (ε : ℂ) • partialTranspose Q := by
          simp only [Pε, partialTranspose_add, partialTranspose_smul, P, X,
            partialTranspose_partialTranspose]
          abel
        rw [heq]
        exact hσ.add (hQ_pt_psd.smul hεc)
      have hres := hmain Pε ψ lam hPε hPεψ hPεpos hψ_norm hψ_ent hlam hσε
      have hv := posSemidef_re_nonneg hres v
      have heq : partialTranspose Pε +
          (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
          (partialTranspose P + (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) +
          (ε : ℂ) • partialTranspose Q := by
        simp only [Pε, partialTranspose_add, partialTranspose_smul]
        abel
      rw [heq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hv
      exact hv
    -- Pass to limit ε → 0⁺
    by_contra hlt
    push Not at hlt
    set a := (star v ⬝ᵥ (partialTranspose P +
      (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v).re
    set b := (star v ⬝ᵥ (partialTranspose (1 - Matrix.vecMulVec ψ (star ψ))).mulVec v).re
    have hb : 0 ≤ b := posSemidef_re_nonneg (partialTranspose_one_sub_proj_posSemidef ψ hψ_norm) v
    have hε : 0 < (-a) / (2 * (b + 1)) := div_pos (neg_pos.mpr hlt) (by linarith)
    have hcontra := hε_bound ((-a) / (2 * (b + 1))) hε
    have h1 : (-a) / (2 * (b + 1)) * b < -a := by
      have : (-a) / (2 * (b + 1)) * b ≤ (-a) / (2 * (b + 1)) * (b + 1) := by
        gcongr; linarith
      have h2 : (-a) / (2 * (b + 1)) * (b + 1) = (-a) / 2 := by
        field_simp [show b + 1 ≠ 0 by linarith]
      linarith
    linarith

/-! ### Part 4: Autonne–Takagi factorization, $SO(3, \mathbb{C}) \to SL_2(\mathbb{C})$ lift, and Normal Form -/

/-- Householder unitary extending any unit vector `u` to column `0` of a unitary matrix `Q`. -/
private lemma exists_unitary_col_zero {k : ℕ} (u : Fin (k + 1) → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ∃ Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ,
      Qᴴ * Q = 1 ∧ Q.mulVec (Pi.single 0 1) = u := by
  let e0 : Fin (k + 1) → ℂ := Pi.single 0 1
  -- Pick unit-modulus phase θ such that θ * u 0 = -(‖u 0‖ : ℂ)
  let θ : ℂ := if u 0 = 0 then 1 else -((starRingEnd ℂ) (u 0)) / (‖u 0‖ : ℂ)
  have hθ_norm : (starRingEnd ℂ) θ * θ = 1 := by
    by_cases h0 : u 0 = 0
    · simp [θ, h0]
    · have hn : (‖u 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hconj : (starRingEnd ℂ) (u 0) * u 0 = ((‖u 0‖ : ℂ) ^ 2) :=
        Complex.conj_mul' (u 0)
      simp only [θ, h0, ↓reduceIte, map_div₀, map_neg, starRingEnd_self_apply, Complex.conj_ofReal]
      field_simp [hn]
      linear_combination hconj
  have hθu0 : θ * u 0 = -((‖u 0‖ : ℂ)) := by
    by_cases h0 : u 0 = 0
    · simp [θ, h0]
    · have hn : (‖u 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hconj : (starRingEnd ℂ) (u 0) * u 0 = ((‖u 0‖ : ℂ) ^ 2) :=
        Complex.conj_mul' (u 0)
      simp only [θ, h0, ↓reduceIte]
      field_simp [hn]
      linear_combination -hconj
  let v : Fin (k + 1) → ℂ := θ • u - e0
  have he0_dot : star e0 ⬝ᵥ e0 = 1 := by
    simp [e0, dotProduct, Pi.single_apply]
  have he0_u : star e0 ⬝ᵥ u = u 0 := by
    simp [e0, dotProduct, Pi.single_apply]
  have hu_e0 : star u ⬝ᵥ e0 = (starRingEnd ℂ) (u 0) := by
    simp [e0, dotProduct, Pi.single_apply]
  have hv_e0 : star v ⬝ᵥ e0 = -((‖u 0‖ : ℂ) + 1) := by
    simp only [v, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hu_e0, he0_dot,
      smul_eq_mul, RCLike.star_def]
    have hconj : (starRingEnd ℂ) θ * (starRingEnd ℂ) (u 0) = -((‖u 0‖ : ℂ)) := by
      have := congrArg (starRingEnd ℂ) hθu0
      simpa [map_mul, map_neg, Complex.conj_ofReal] using this
    rw [hconj]; ring
  have hv_dot : star v ⬝ᵥ v = 2 * ((‖u 0‖ : ℂ) + 1) := by
    simp only [v, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hu, he0_dot, he0_u, hu_e0, smul_eq_mul, RCLike.star_def]
    have hconj : (starRingEnd ℂ) θ * (starRingEnd ℂ) (u 0) = -((‖u 0‖ : ℂ)) := by
      have := congrArg (starRingEnd ℂ) hθu0
      simpa [map_mul, map_neg, Complex.conj_ofReal] using this
    linear_combination hθ_norm - hθu0 - hconj
  have hden : ((‖u 0‖ : ℂ) + 1) ≠ 0 := by
    have hpos : (0 : ℝ) < ‖u 0‖ + 1 := by linarith [norm_nonneg (u 0)]
    exact_mod_cast hpos.ne'
  let c : ℂ := ((‖u 0‖ : ℂ) + 1)⁻¹
  let H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := 1 - c • Matrix.vecMulVec v (star v)
  have hc_conj : (starRingEnd ℂ) c = c := by
    simp [c]
  have hH_herm : Hᴴ = H := by
    ext i j
    simp only [H, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, smul_eq_mul, map_sub, map_mul,
      hc_conj, starRingEnd_self_apply]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij, mul_comm]
  have hH_sq : H * H = 1 := by
    have hvv : Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
        (star v ⬝ᵥ v) • Matrix.vecMulVec v (star v) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.star_apply,
        smul_eq_mul, dotProduct]
      calc ∑ r, v i * star (v r) * (v r * star (v j))
          = v i * (∑ r, star (v r) * v r) * star (v j) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ r, star (v r) * v r) * (v i * star (v j)) := by ring
    simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hvv,
      hv_dot, smul_smul]
    have h2 : c * (c * (2 * ((‖u 0‖ : ℂ) + 1))) = c + c := by
      dsimp only [c]; field_simp [hden]; ring
    rw [h2, add_smul]
    abel
  have hHe0 : H.mulVec e0 = θ • u := by
    simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hv_e0]
    have hcm : c • MulOpposite.op (-((‖u 0‖ : ℂ) + 1)) • v = -v := by
      ext i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      dsimp only [c]
      field_simp [hden]
    rw [hcm, sub_neg_eq_add]
    simp [v]
  refine ⟨(starRingEnd ℂ) θ • H, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_smul, RCLike.star_def, starRingEnd_self_apply, hH_herm,
      Matrix.smul_mul, Matrix.mul_smul, hH_sq, smul_smul]
    rw [hθ_norm, one_smul]
  · rw [Matrix.smul_mulVec]
    change (starRingEnd ℂ) θ • H.mulVec e0 = u
    rw [hHe0, smul_smul, hθ_norm, one_smul]

/-- Autonne–Takagi factorization: every complex symmetric matrix $S = S^T$ can be
unitarily congruently diagonalized to a nonnegative real diagonal matrix. -/
private lemma takagi_factorization :
    ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℂ), Sᵀ = S →
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ),
      Uᴴ * U = 1 ∧ (∀ i, 0 ≤ s i) ∧
      Uᴴ * S * U.map (starRingEnd ℂ) = Matrix.diagonal (fun i => (s i : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro S _
    refine ⟨1, Fin.elim0, by simp, fun i => i.elim0, ?_⟩
    ext i; exact i.elim0
  | succ k ih =>
    intro S hS
    -- Step 1: Find unit vector u and s₀ ≥ 0 with S *ᵥ star u = s₀ • u
    have hH_psd : (S * Sᴴ).PosSemidef := by
      simpa using (Matrix.PosSemidef.one (n := Fin (k + 1)) (R := ℂ)).mul_mul_conjTranspose_same S
    have hH := hH_psd.isHermitian
    let v : Fin (k + 1) → ℂ := (hH.eigenvectorBasis 0).ofLp
    let μ : ℝ := hH.eigenvalues 0
    have hμ : 0 ≤ μ := (hH.posSemidef_iff_eigenvalues_nonneg.mp hH_psd) 0
    let s₀ : ℝ := Real.sqrt μ
    have hs₀ : 0 ≤ s₀ := Real.sqrt_nonneg μ
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 0
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      have hsum : star v ⬝ᵥ v = ∑ p, ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.conj_mul']
      rw [hsum, ← Complex.ofReal_sum]
      exact_mod_cast this
    have hHv : (S * Sᴴ).mulVec v = (μ : ℂ) • v := by
      simpa [v, μ, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis 0
    have hS_star_S_star : S.mulVec (star (S.mulVec (star v))) = (μ : ℂ) • v := by
      have h1 : star (S.mulVec (star v)) = Sᴴ.mulVec v := by
        ext i
        simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : S j i = S i j := congr_fun (congr_fun hS i) j
        rw [hji]
      rw [h1, Matrix.mulVec_mulVec, hHv]
    obtain ⟨u, hu_dot, hu_eig⟩ : ∃ u : Fin (k + 1) → ℂ,
        star u ⬝ᵥ u = 1 ∧ S.mulVec (star u) = (s₀ : ℂ) • u := by
      by_cases hs0 : s₀ = 0
      · have hμ0 : μ = 0 := by
          have := Real.sq_sqrt hμ
          change s₀ ^ 2 = μ at this
          rw [hs0] at this; linarith
        have hSv : Sᴴ.mulVec v = 0 := by
          have hnorm : star (Sᴴ.mulVec v) ⬝ᵥ Sᴴ.mulVec v = 0 := by
            calc star (Sᴴ.mulVec v) ⬝ᵥ Sᴴ.mulVec v
                = (star v ᵥ* (Sᴴ)ᴴ) ⬝ᵥ Sᴴ.mulVec v := by rw [Matrix.star_mulVec]
              _ = star v ⬝ᵥ (S * Sᴴ).mulVec v := by
                  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
                    Matrix.mulVec_mulVec]
              _ = 0 := by rw [hHv, hμ0]; simp
          ext i
          have hre : ∑ j, ‖(Sᴴ.mulVec v) j‖ ^ 2 = 0 := by
            have hsum : star (Sᴴ.mulVec v) ⬝ᵥ Sᴴ.mulVec v =
                ((∑ j, ‖(Sᴴ.mulVec v) j‖ ^ 2 : ℝ) : ℂ) := by
              simp [dotProduct, Complex.conj_mul']
            rw [hsum] at hnorm
            exact_mod_cast hnorm
          have hi : ‖(Sᴴ.mulVec v) i‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hre i (Finset.mem_univ _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
        refine ⟨v, hv_dot, ?_⟩
        have h1 : S.mulVec (star v) = star (Sᴴ.mulVec v) := by
          ext i
          simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hji : S j i = S i j := congr_fun (congr_fun hS i) j
          rw [hji]
        rw [h1, hSv, hs0]; simp
      · have hs0_pos : 0 < s₀ := lt_of_le_of_ne hs₀ (Ne.symm hs0)
        have hsq : (s₀ : ℂ) * (s₀ : ℂ) = (μ : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hμ
        let w₁ : Fin (k + 1) → ℂ := (s₀ : ℂ) • v + S.mulVec (star v)
        let w₂ : Fin (k + 1) → ℂ := Complex.I • ((s₀ : ℂ) • v - S.mulVec (star v))
        have hw₁ : S.mulVec (star w₁) = (s₀ : ℂ) • w₁ := by
          simp only [w₁, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            hS_star_S_star, RCLike.star_def, Complex.conj_ofReal, smul_add, smul_smul, hsq]
          abel
        have hw₂ : S.mulVec (star w₂) = (s₀ : ℂ) • w₂ := by
          simp only [w₂, star_smul, star_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
            hS_star_S_star, RCLike.star_def, Complex.conj_I, map_mul, Complex.conj_ofReal,
            smul_sub, smul_smul]
          ext i
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          linear_combination Complex.I * v i * (-hsq)
        have hne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
          by_contra hall
          push Not at hall
          have hlin : w₁ - Complex.I • w₂ = (2 * s₀ : ℂ) • v := by
            ext i
            simp only [w₁, w₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring_nf
            rw [Complex.I_sq]; ring
          rw [hall.1, hall.2, smul_zero, sub_zero] at hlin
          have h2s : (2 * s₀ : ℂ) ≠ 0 := by
            exact_mod_cast (show (2 : ℝ) * s₀ ≠ 0 by linarith)
          have hv0 : v = 0 := by
            have := congrArg (fun x => (2 * s₀ : ℂ)⁻¹ • x) hlin.symm
            rw [smul_zero, smul_smul, inv_mul_cancel₀ h2s, one_smul] at this
            exact this
          rw [hv0] at hv_dot
          simp at hv_dot
        have hnorm_helper : ∀ w : Fin (k + 1) → ℂ, w ≠ 0 → S.mulVec (star w) = (s₀ : ℂ) • w →
            ∃ u : Fin (k + 1) → ℂ, star u ⬝ᵥ u = 1 ∧ S.mulVec (star u) = (s₀ : ℂ) • u := by
          intro w hw hSw
          let r : ℝ := Real.sqrt (∑ i, ‖w i‖ ^ 2)
          have hr_sq : 0 < ∑ i, ‖w i‖ ^ 2 := by
            obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
              by_contra h0; push Not at h0; exact hw (funext h0)
            exact Finset.sum_pos' (fun j _ => sq_nonneg _)
              ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          refine ⟨(r : ℂ)⁻¹ • w, ?_, ?_⟩
          · have hwd : star w ⬝ᵥ w = ((r : ℂ) ^ 2) := by
              have hsum : star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
                simp [dotProduct, Complex.conj_mul']
              rw [hsum]
              exact_mod_cast (Real.sq_sqrt hr_sq.le).symm
            simp only [star_smul, smul_dotProduct, dotProduct_smul, hwd, smul_eq_mul,
              RCLike.star_def, map_inv₀, Complex.conj_ofReal]
            field_simp [hr_ne]
          · simp only [star_smul, Matrix.mulVec_smul, hSw, RCLike.star_def, map_inv₀,
              Complex.conj_ofReal, smul_smul]
            rw [mul_comm]
        rcases hne with h1 | h2
        · exact hnorm_helper w₁ h1 hw₁
        · exact hnorm_helper w₂ h2 hw₂
    -- Step 2: Extend u to a unitary Q with Q *ᵥ e₀ = u
    obtain ⟨Q, hQ_unit, hQ_col⟩ := exists_unitary_col_zero u hu_dot
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Qᴴ * S * Q.map (starRingEnd ℂ)
    have hM_sym : Mᵀ = M := by
      ext i j
      simp only [M, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply, RCLike.star_def]
      calc ∑ x, (∑ y, (starRingEnd ℂ) (Q y j) * S y x) * (starRingEnd ℂ) (Q x i)
          = ∑ y, ∑ x, (starRingEnd ℂ) (Q x i) * S x y * (starRingEnd ℂ) (Q y j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hxy : S y x = S x y := congr_fun (congr_fun hS x) y
              rw [hxy]; ring
        _ = ∑ x, (∑ y, (starRingEnd ℂ) (Q y i) * S y x) * (starRingEnd ℂ) (Q x j) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
    have hM_col0 : M.mulVec (Pi.single 0 1) = (s₀ : ℂ) • Pi.single 0 1 := by
      have hQstar : (Q.map (starRingEnd ℂ)).mulVec (Pi.single 0 1) = star u := by
        rw [← hQ_col]
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, RCLike.star_def]
      calc M.mulVec (Pi.single 0 1)
          = Qᴴ.mulVec (S.mulVec ((Q.map (starRingEnd ℂ)).mulVec (Pi.single 0 1))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = Qᴴ.mulVec (S.mulVec (star u)) := by rw [hQstar]
        _ = (s₀ : ℂ) • Qᴴ.mulVec u := by rw [hu_eig, Matrix.mulVec_smul]
        _ = (s₀ : ℂ) • (Qᴴ * Q).mulVec (Pi.single 0 1) := by
              rw [← hQ_col, Matrix.mulVec_mulVec]
        _ = (s₀ : ℂ) • Pi.single 0 1 := by rw [hQ_unit, Matrix.one_mulVec]
    have hM_i0 : ∀ i : Fin (k + 1), M i 0 = if i = 0 then (s₀ : ℂ) else 0 := fun i => by
      have := congr_fun hM_col0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hM_0j : ∀ j : Fin (k + 1), M 0 j = if j = 0 then (s₀ : ℂ) else 0 := fun j => by
      have hsym : M 0 j = M j 0 := congr_fun (congr_fun hM_sym j) 0
      rw [hsym, hM_i0]
    -- Step 3: Apply IH to lower-right k × k symmetric block S'
    let S' : Matrix (Fin k) (Fin k) ℂ := fun i j => M i.succ j.succ
    have hS'_sym : S'ᵀ = S' := by
      ext i j; exact congr_fun (congr_fun hM_sym i.succ) j.succ
    obtain ⟨U', s', hU'_unit, hs'_nonneg, hU'_diag⟩ := ih S' hS'_sym
    -- Block-diagonal lift W = diag(1, U')
    let W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hW_unit : Wᴴ * W = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [W]
      · simp [W, (Fin.succ_ne_zero _).symm]
      · simp [W, Fin.succ_ne_zero]
      · have := congr_fun (congr_fun hU'_unit i') j'
        simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    let sNew : Fin (k + 1) → ℝ := Fin.cons s₀ s'
    have hW_diag : Wᴴ * M * W.map (starRingEnd ℂ) =
        Matrix.diagonal (fun i => (sNew i : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.diagonal_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [W, hM_0j, sNew]
      · simp [W, hM_0j, (Fin.succ_ne_zero _).symm]
      · simp [W, hM_i0, Fin.succ_ne_zero]
      · have := congr_fun (congr_fun hU'_diag i') j'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
          Matrix.diagonal_apply] at this
        simpa [W, hM_i0, hM_0j, sNew, S', RCLike.star_def] using this
    refine ⟨Q * W, sNew, ?_, ?_, ?_⟩
    · calc (Q * W)ᴴ * (Q * W) = Wᴴ * (Qᴴ * Q) * W := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQ_unit, Matrix.mul_one, hW_unit]
    · intro i
      exact Fin.cases hs₀ hs'_nonneg i
    · have hmap : (Q * W).map (starRingEnd ℂ) = Q.map (starRingEnd ℂ) * W.map (starRingEnd ℂ) := by
        ext i j; simp [Matrix.mul_apply]
      calc (Q * W)ᴴ * S * (Q * W).map (starRingEnd ℂ)
          = Wᴴ * M * W.map (starRingEnd ℂ) := by
              rw [Matrix.conjTranspose_mul, hmap]; simp only [M, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (sNew i : ℂ)) := hW_diag

/-- Every $3 \times 3$ Hermitian strictly positive definite matrix can be diagonalized by
congruence with some $R \in SO(3, \mathbb{C})$ so that the largest diagonal entry is in slot `0`. -/
private lemma diag_posDef_by_SO3C (H₀ : Matrix (Fin 3) (Fin 3) ℂ)
    (hH₀ : H₀.IsHermitian)
    (hpos : ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H₀.mulVec v).re) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
      R * Rᵀ = 1 ∧ R.det = 1 ∧ (∀ i, 0 < d i) ∧ d 0 ≤ d 1 ∧ d 2 ≤ d 1 ∧
      R * H₀ * Rᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  let U : Matrix (Fin 3) (Fin 3) ℂ := hH₀.eigenvectorUnitary.1
  have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH₀.eigenvectorUnitary.2
  have hU_unit' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH₀.eigenvectorUnitary.2
  have hspec : H₀ = U * Matrix.diagonal (fun i => (hH₀.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hH₀.spectral_theorem
  have heig_pos : ∀ i : Fin 3, 0 < hH₀.eigenvalues i := by
    intro i
    let v : Fin 3 → ℂ := (hH₀.eigenvectorBasis i).ofLp
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have := hH₀.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      have hsum : star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.conj_mul']
      rw [hsum]; exact_mod_cast this
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0] at hv_dot; simp at hv_dot
    have hmul : H₀.mulVec v = (hH₀.eigenvalues i : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hH₀.mulVec_eigenvectorBasis i
    have hcalc : (star v ⬝ᵥ H₀.mulVec v).re = hH₀.eigenvalues i := by
      rw [hmul, dotProduct_smul, hv_dot]; simp
    rw [← hcalc]
    exact hpos v hv_ne
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i) : ℂ)) * Uᴴ
  let Binv : Matrix (Fin 3) (Fin 3) ℂ :=
    U * Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) * Uᴴ
  have hBinv_herm : Binvᴴ = Binv := by
    have hdiag_herm :
        (Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)))ᴴ =
        Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
      · simp only [hij, Ne.symm hij, ↓reduceIte, star_zero]
    dsimp only [Binv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdiag_herm, Matrix.mul_assoc]
  have hBinv_H0 : Binv * H₀ * Binvᴴ = 1 := by
    rw [hBinv_herm]
    have hmul1 : Binv * H₀ * Binv =
        U * (Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) *
          Matrix.diagonal (fun i => (hH₀.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ))) * Uᴴ := by
      calc Binv * H₀ * Binv
          = U * Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i => (hH₀.eigenvalues i : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) * Uᴴ := by
              conv_lhs => rw [hspec]
              simp only [Binv, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) *
            Matrix.diagonal (fun i => (hH₀.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ))) * Uᴴ := by
              rw [hU_unit, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i =>
        (((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ) * (hH₀.eigenvalues i : ℂ) *
        ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ))) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hpos_i : 0 < hH₀.eigenvalues i := heig_pos i
        have hsq : Real.sqrt (hH₀.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos_i).ne'
        have hreal : (Real.sqrt (hH₀.eigenvalues i))⁻¹ * hH₀.eigenvalues i *
            (Real.sqrt (hH₀.eigenvalues i))⁻¹ = 1 := by
          have : Real.sqrt (hH₀.eigenvalues i) * Real.sqrt (hH₀.eigenvalues i) =
              hH₀.eigenvalues i := Real.mul_self_sqrt hpos_i.le
          field_simp [hsq]
          linarith
        exact_mod_cast hreal
      · simp [hij]
    rw [hdiag1, Matrix.mul_one, hU_unit']
  have hBinv_B : Binv * B = 1 := by
    have hmul : Binv * B =
        U * (Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) *
          Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i) : ℂ))) * Uᴴ := by
      calc Binv * B
          = U * Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i) : ℂ)) * Uᴴ := by
              simp only [Binv, B, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i) : ℂ))) * Uᴴ := by
              rw [hU_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i =>
        (((Real.sqrt (hH₀.eigenvalues i))⁻¹ : ℂ) * (Real.sqrt (hH₀.eigenvalues i) : ℂ))) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hsq : (Real.sqrt (hH₀.eigenvalues i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig_pos i)).ne'
        exact inv_mul_cancel₀ hsq
      · simp [hij]
    rw [hdiag1, Matrix.mul_one, hU_unit']
  -- Apply Takagi to S = Binv * Binvᵀ
  let S : Matrix (Fin 3) (Fin 3) ℂ := Binv * Binvᵀ
  have hS_sym : Sᵀ = S := by
    simp [S, Matrix.transpose_mul]
  obtain ⟨W, s, hW_unit, hs_nonneg, hW_diag⟩ := takagi_factorization 3 S hS_sym
  have hs_pos : ∀ i : Fin 3, 0 < s i := by
    intro i
    have hB_Binv : B * Binv = 1 := mul_eq_one_comm.mp hBinv_B
    have hB_inv : S * (Bᵀ * B) = 1 := by
      calc S * (Bᵀ * B) = Binv * (Binvᵀ * Bᵀ) * B := by simp only [S, Matrix.mul_assoc]
        _ = Binv * (B * Binv)ᵀ * B := by rw [← Matrix.transpose_mul]
        _ = Binv * (1 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * B := by rw [hB_Binv]
        _ = Binv * B := by simp
        _ = 1 := hBinv_B
    have hW_map_inv : (W.map (starRingEnd ℂ)) * Wᵀ = 1 := by
      have hWHT : Wᴴᵀ = W.map (starRingEnd ℂ) := by
        ext a b; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def]
      have h1 : Wᵀ * W.map (starRingEnd ℂ) = 1 := by
        have := congrArg Matrix.transpose hW_unit
        rw [Matrix.transpose_mul, hWHT, Matrix.transpose_one] at this
        exact this
      exact mul_eq_one_comm.mp h1
    have hprod : Matrix.diagonal (fun j => (s j : ℂ)) * (Wᵀ * (Bᵀ * B) * W) = 1 := by
      rw [← hW_diag]
      calc (Wᴴ * S * W.map (starRingEnd ℂ)) * (Wᵀ * (Bᵀ * B) * W)
          = Wᴴ * S * ((W.map (starRingEnd ℂ) * Wᵀ) * ((Bᵀ * B) * W)) := by
              simp only [Matrix.mul_assoc]
        _ = Wᴴ * (S * (Bᵀ * B)) * W := by
              rw [hW_map_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = Wᴴ * W := by rw [hB_inv, Matrix.mul_one]
        _ = 1 := hW_unit
    have hii := congr_fun (congr_fun hprod i) i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply_eq] at hii
    rw [Finset.sum_eq_single i] at hii
    · simp only [↓reduceIte] at hii
      have hne : (s i : ℂ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hii; exact zero_ne_one hii
      exact lt_of_le_of_ne (hs_nonneg i) (Ne.symm (Complex.ofReal_ne_zero.mp hne))
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Construct R₀ = diag(s_i^{-1/2}) * Wᴴ * Binv
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => ((Real.sqrt (s i))⁻¹ : ℂ))
  let R₀ : Matrix (Fin 3) (Fin 3) ℂ := D * Wᴴ * Binv
  have hD_trans : Dᵀ = D := Matrix.diagonal_transpose _
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hR₀_orth : R₀ * R₀ᵀ = 1 := by
    have hR₀T : R₀ᵀ = Binvᵀ * W.map (starRingEnd ℂ) * D := by
      have hWHT : Wᴴᵀ = W.map (starRingEnd ℂ) := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def]
      simp only [R₀, Matrix.transpose_mul, hD_trans, hWHT, Matrix.mul_assoc]
    rw [hR₀T]
    calc (D * Wᴴ * Binv) * (Binvᵀ * W.map (starRingEnd ℂ) * D)
        = D * (Wᴴ * S * W.map (starRingEnd ℂ)) * D := by simp only [S, Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun i => (s i : ℂ)) * D := by rw [hW_diag]
      _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              have hsq : Real.sqrt (s i) ≠ 0 := (Real.sqrt_pos.mpr (hs_pos i)).ne'
              have hreal : (Real.sqrt (s i))⁻¹ * s i * (Real.sqrt (s i))⁻¹ = 1 := by
                have := Real.mul_self_sqrt (hs_pos i).le
                field_simp [hsq]; linarith
              exact_mod_cast hreal
            · simp [hij]
  have hR₀_diag : R₀ * H₀ * R₀ᴴ = Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ)) := by
    calc (D * Wᴴ * Binv) * H₀ * (D * Wᴴ * Binv)ᴴ
        = D * Wᴴ * (Binv * H₀ * Binvᴴ) * W * D := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
              Matrix.mul_assoc]
      _ = D * (Wᴴ * W) * D := by rw [hBinv_H0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D * D := by rw [hW_unit, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq]
              have hreal : (Real.sqrt (s i))⁻¹ * (Real.sqrt (s i))⁻¹ = (s i)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt (hs_pos i).le]
              exact_mod_cast hreal
            · simp [hij]
  -- Adjust sign of row 0 so det = 1
  have hdet_sq : R₀.det * R₀.det = 1 := by
    calc R₀.det * R₀.det = R₀.det * R₀ᵀ.det := by rw [Matrix.det_transpose]
      _ = (R₀ * R₀ᵀ).det := (Matrix.det_mul R₀ R₀ᵀ).symm
      _ = 1 := by rw [hR₀_orth, Matrix.det_one]
  let sgn : ℂ := if R₀.det = 1 then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by
    by_cases h1 : R₀.det = 1 <;> simp [sgn, h1]
  have hsgn_conj : (starRingEnd ℂ) sgn = sgn := by
    by_cases h1 : R₀.det = 1 <;> simp [sgn, h1]
  have hsgn_det : sgn * R₀.det = 1 := by
    by_cases h1 : R₀.det = 1
    · simp [sgn, h1]
    · have hneg : R₀.det = -1 := by
        rcases mul_self_eq_one_iff.mp hdet_sq with h | h
        · exact absurd h h1
        · exact h
      simp only [sgn, h1, ↓reduceIte]
      rw [hneg]; ring
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![sgn, 1, 1]
  have hE_det : E.det = sgn := by
    rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three]
  have hE_orth : E * Eᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hsgn_sq]
  have hE_herm : Eᴴ = E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, hsgn_conj]
  let R₁ : Matrix (Fin 3) (Fin 3) ℂ := E * R₀
  have hR₁_orth : R₁ * R₁ᵀ = 1 := by
    calc (E * R₀) * (E * R₀)ᵀ = E * (R₀ * R₀ᵀ) * Eᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = E * Eᵀ := by rw [hR₀_orth, Matrix.mul_one]
      _ = 1 := hE_orth
  have hR₁_det : R₁.det = 1 := by
    rw [Matrix.det_mul, hE_det, hsgn_det]
  have hR₁_diag : R₁ * H₀ * R₁ᴴ = Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ)) := by
    calc (E * R₀) * H₀ * (E * R₀)ᴴ = E * (R₀ * H₀ * R₀ᴴ) * E := by
            rw [Matrix.conjTranspose_mul, hE_herm]; simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ)) * E := by rw [hR₀_diag]
      _ = Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [hsgn_sq, mul_comm, mul_left_comm]
  -- Cyclic permutation so largest diagonal entry d₀ is in slot 0
  let d₀ : Fin 3 → ℝ := fun i => (s i)⁻¹
  have hd₀_pos : ∀ i, 0 < d₀ i := fun i => inv_pos.mpr (hs_pos i)
  -- Pick k₀ : Fin 3 maximizing d₀, then shift by k = k₀ + 2 so slot 1 gets d₀ k₀
  obtain ⟨k₀, _, hk_max⟩ := Finset.exists_max_image Finset.univ d₀ Finset.univ_nonempty
  let k : Fin 3 := k₀ + 2
  have hk1 : (1 : Fin 3) + k = k₀ := by fin_cases k₀ <;> rfl
  let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i + k = j then 1 else 0
  have hC_orth : C * Cᵀ = 1 := by
    fin_cases k₀ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, k, Matrix.mul_apply])
  have hC_det : C.det = 1 := by
    fin_cases k₀ <;> simp [C, k, Matrix.det_fin_three]
  have hC_herm : Cᴴ = Cᵀ := by
    ext i j; simp only [C, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> simp
  let R : Matrix (Fin 3) (Fin 3) ℂ := C * R₁
  let d : Fin 3 → ℝ := fun i => d₀ (i + k)
  refine ⟨R, d, ?_, ?_, fun i => hd₀_pos (i + k), ?_, ?_, ?_⟩
  · calc (C * R₁) * (C * R₁)ᵀ = C * (R₁ * R₁ᵀ) * Cᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = C * Cᵀ := by rw [hR₁_orth, Matrix.mul_one]
      _ = 1 := hC_orth
  · rw [Matrix.det_mul, hC_det, hR₁_det, one_mul]
  · simpa [d, hk1] using hk_max (0 + k) (Finset.mem_univ _)
  · simpa [d, hk1] using hk_max (2 + k) (Finset.mem_univ _)
  · have hd₀_eq : (fun i => ((s i)⁻¹ : ℂ)) = (fun i => (d₀ i : ℂ)) := by
      ext i; simp [d₀]
    calc (C * R₁) * H₀ * (C * R₁)ᴴ
        = C * (R₁ * H₀ * R₁ᴴ) * Cᵀ := by
            rw [Matrix.conjTranspose_mul, hC_herm]; simp only [Matrix.mul_assoc]
      _ = C * Matrix.diagonal (fun i => (d₀ i : ℂ)) * Cᵀ := by rw [hR₁_diag, hd₀_eq]
      _ = Matrix.diagonal (fun i => (d i : ℂ)) := by
            fin_cases k₀ <;> (ext i j; fin_cases i <;> fin_cases j <;>
              simp [C, k, d, Matrix.mul_apply])

/-- Standard Pauli matrices $\sigma_0 = \sigma_x, \sigma_1 = \sigma_y, \sigma_2 = \sigma_z$. -/
private def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

/-- Lifting $R \in SO(3, \mathbb{C})$ to $X \in SL_2(\mathbb{C})$ such that
$(\sum_k R_{kj} \sigma_k) X = X \sigma_j$ for all $j \in \text{Fin } 3$. -/
private lemma lift_SO3C_to_SL2C (R : Matrix (Fin 3) (Fin 3) ℂ)
    (hR_orth : R * Rᵀ = 1) (hR_det : R.det = 1) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.det = 1 ∧
      ∀ j : Fin 3, (∑ k : Fin 3, R k j • pauli k) * X = X * pauli j := by
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j => ∑ k : Fin 3, R k j • pauli k
  have hR_orth' : Rᵀ * R = 1 := mul_eq_one_comm.mp hR_orth
  have hcol : ∀ p q : Fin 3, R 0 p * R 0 q + R 1 p * R 1 q + R 2 p * R 2 q =
      if p = q then 1 else 0 := by
    intro p q
    have := congr_fun (congr_fun hR_orth' p) q
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using this
  have hadj : R.adjugate = Rᵀ := by
    have h1 : R.adjugate * R = 1 := by rw [Matrix.adjugate_mul, hR_det, one_smul]
    calc R.adjugate = R.adjugate * (R * Rᵀ) := by rw [hR_orth, Matrix.mul_one]
      _ = (R.adjugate * R) * Rᵀ := by rw [Matrix.mul_assoc]
      _ = Rᵀ := by rw [h1, Matrix.one_mul]
  have hc00 : R 1 1 * R 2 2 - R 2 1 * R 1 2 = R 0 0 := by
    have := congr_fun (congr_fun hadj 0) 0
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc01 : R 1 2 * R 2 0 - R 2 2 * R 1 0 = R 0 1 := by
    have := congr_fun (congr_fun hadj 1) 0
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc02 : R 1 0 * R 2 1 - R 2 0 * R 1 1 = R 0 2 := by
    have := congr_fun (congr_fun hadj 2) 0
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc10 : R 2 1 * R 0 2 - R 0 1 * R 2 2 = R 1 0 := by
    have := congr_fun (congr_fun hadj 0) 1
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc11 : R 2 2 * R 0 0 - R 0 2 * R 2 0 = R 1 1 := by
    have := congr_fun (congr_fun hadj 1) 1
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc12 : R 2 0 * R 0 1 - R 0 0 * R 2 1 = R 1 2 := by
    have := congr_fun (congr_fun hadj 2) 1
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc20 : R 0 1 * R 1 2 - R 1 1 * R 0 2 = R 2 0 := by
    have := congr_fun (congr_fun hadj 0) 2
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc21 : R 0 2 * R 1 0 - R 1 2 * R 0 0 = R 2 1 := by
    have := congr_fun (congr_fun hadj 1) 2
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hc22 : R 0 0 * R 1 1 - R 1 0 * R 0 1 = R 2 2 := by
    have := congr_fun (congr_fun hadj 2) 2
    simp [Matrix.adjugate_fin_three] at this; linear_combination this
  have hcol00 := hcol 0 0; have hcol11 := hcol 1 1; have hcol22 := hcol 2 2
  have hcol01 := hcol 0 1; have hcol02 := hcol 0 2; have hcol12 := hcol 1 2
  simp only [↓reduceIte] at hcol00 hcol11 hcol22
  simp only [Fin.reduceEq, ↓reduceIte] at hcol01 hcol02 hcol12
  -- Pauli multiplication rules for σ and for A
  have hs00 : pauli 0 * pauli 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs11 : pauli 1 * pauli 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs22 : pauli 2 * pauli 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs01 : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs10 : pauli 1 * pauli 0 = (-Complex.I) • pauli 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs12 : pauli 1 * pauli 2 = Complex.I • pauli 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs21 : pauli 2 * pauli 1 = (-Complex.I) • pauli 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs20 : pauli 2 * pauli 0 = Complex.I • pauli 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hs02 : pauli 0 * pauli 2 = (-Complex.I) • pauli 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_mul : ∀ p q : Fin 3,
      A p * A q = (R 0 p * R 0 q + R 1 p * R 1 q + R 2 p * R 2 q) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (R 1 p * R 2 q - R 2 p * R 1 q)) • pauli 0 +
        (Complex.I * (R 2 p * R 0 q - R 0 p * R 2 q)) • pauli 1 +
        (Complex.I * (R 0 p * R 1 q - R 1 p * R 0 q)) • pauli 2 := by
    intro p q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, pauli] <;>
      (ring_nf; rw [Complex.I_sq]; ring)
  have hA00 : A 0 * A 0 = 1 := by rw [hA_mul, hcol00]; simp [mul_comm]
  have hA11 : A 1 * A 1 = 1 := by rw [hA_mul, hcol11]; simp [mul_comm]
  have hA22 : A 2 * A 2 = 1 := by rw [hA_mul, hcol22]; simp [mul_comm]
  have hA01 : A 0 * A 1 = Complex.I • A 2 := by
    rw [hA_mul, hcol01, hc02, hc12, hc22]
    simp only [zero_smul, zero_add, A, Fin.sum_univ_three, smul_add, smul_smul, add_assoc]
  have hA12 : A 1 * A 2 = Complex.I • A 0 := by
    rw [hA_mul, hcol12, hc00, hc10, hc20]
    simp only [zero_smul, zero_add, A, Fin.sum_univ_three, smul_add, smul_smul, add_assoc]
  have hA20 : A 2 * A 0 = Complex.I • A 1 := by
    rw [hA_mul]
    have h20 : R 0 2 * R 0 0 + R 1 2 * R 1 0 + R 2 2 * R 2 0 = 0 := by linear_combination hcol02
    have h01' : R 1 2 * R 2 0 - R 2 2 * R 1 0 = R 0 1 := by linear_combination hc01
    have h11' : R 2 2 * R 0 0 - R 0 2 * R 2 0 = R 1 1 := by linear_combination hc11
    have h21' : R 0 2 * R 1 0 - R 1 2 * R 0 0 = R 2 1 := by linear_combination hc21
    rw [h20, h01', h11', h21']
    simp only [zero_smul, zero_add, A, Fin.sum_univ_three, smul_add, smul_smul, add_assoc]
  have hA10 : A 1 * A 0 = (-Complex.I) • A 2 := by
    rw [hA_mul]
    have h10 : R 0 1 * R 0 0 + R 1 1 * R 1 0 + R 2 1 * R 2 0 = 0 := by linear_combination hcol01
    have h02' : R 1 1 * R 2 0 - R 2 1 * R 1 0 = -R 0 2 := by linear_combination -hc02
    have h12' : R 2 1 * R 0 0 - R 0 1 * R 2 0 = -R 1 2 := by linear_combination -hc12
    have h22' : R 0 1 * R 1 0 - R 1 1 * R 0 0 = -R 2 2 := by linear_combination -hc22
    rw [h10, h02', h12', h22']
    simp only [zero_smul, zero_add, A, Fin.sum_univ_three, smul_add, smul_smul, mul_neg, neg_mul,
      add_assoc]
  have hA21 : A 2 * A 1 = (-Complex.I) • A 0 := by
    rw [hA_mul]
    have h21 : R 0 2 * R 0 1 + R 1 2 * R 1 1 + R 2 2 * R 2 1 = 0 := by linear_combination hcol12
    have h00' : R 1 2 * R 2 1 - R 2 2 * R 1 1 = -R 0 0 := by linear_combination -hc00
    have h10' : R 2 2 * R 0 1 - R 0 2 * R 2 1 = -R 1 0 := by linear_combination -hc10
    have h20' : R 0 2 * R 1 1 - R 1 2 * R 0 1 = -R 2 0 := by linear_combination -hc20
    rw [h21, h00', h10', h20']
    simp only [zero_smul, zero_add, A, Fin.sum_univ_three, smul_add, smul_smul, mul_neg, neg_mul,
      add_assoc]
  have hA02 : A 0 * A 2 = (-Complex.I) • A 1 := by
    rw [hA_mul, hcol02]
    have h01' : R 1 0 * R 2 2 - R 2 0 * R 1 2 = -R 0 1 := by linear_combination -hc01
    have h11' : R 2 0 * R 0 2 - R 0 0 * R 2 2 = -R 1 1 := by linear_combination -hc11
    have h21' : R 0 0 * R 1 2 - R 1 0 * R 0 2 = -R 2 1 := by linear_combination -hc21
    rw [h01', h11', h21']
    simp only [zero_smul, zero_add, A, Fin.sum_univ_three, smul_add, smul_smul, mul_neg, neg_mul,
      add_assoc]
  -- Define T(Y) = Y + A₀ Y σ₀ + A₁ Y σ₁ + A₂ Y σ₂
  let T : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun Y => Y + A 0 * Y * pauli 0 + A 1 * Y * pauli 1 + A 2 * Y * pauli 2
  have hT_inter : ∀ (a : Fin 3) (Y : Matrix (Fin 2) (Fin 2) ℂ), A a * T Y = T Y * pauli a := by
    intro a Y
    have hconj : A a * T Y * pauli a = T Y := by
      have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hII' : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      fin_cases a
      · dsimp only [Fin.zero_eta, Fin.isValue]
        simp only [T, Matrix.mul_add, Matrix.add_mul]
        have t1 : A 0 * (A 0 * Y * pauli 0) * pauli 0 = Y := by
          calc A 0 * (A 0 * Y * pauli 0) * pauli 0 = (A 0 * A 0) * Y * (pauli 0 * pauli 0) := by
                simp only [Matrix.mul_assoc]
            _ = Y := by rw [hA00, hs00, Matrix.one_mul, Matrix.mul_one]
        have t2 : A 0 * (A 1 * Y * pauli 1) * pauli 0 = A 2 * Y * pauli 2 := by
          calc A 0 * (A 1 * Y * pauli 1) * pauli 0 = (A 0 * A 1) * Y * (pauli 1 * pauli 0) := by
                simp only [Matrix.mul_assoc]
            _ = (Complex.I • A 2) * Y * ((-Complex.I) • pauli 2) := by rw [hA01, hs10]
            _ = (Complex.I * (-Complex.I)) • (A 2 * Y * pauli 2) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
            _ = A 2 * Y * pauli 2 := by rw [hII, one_smul]
        have t3 : A 0 * (A 2 * Y * pauli 2) * pauli 0 = A 1 * Y * pauli 1 := by
          calc A 0 * (A 2 * Y * pauli 2) * pauli 0 = (A 0 * A 2) * Y * (pauli 2 * pauli 0) := by
                simp only [Matrix.mul_assoc]
            _ = ((-Complex.I) • A 1) * Y * (Complex.I • pauli 1) := by rw [hA02, hs20]
            _ = ((-Complex.I) * Complex.I) • (A 1 * Y * pauli 1) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
            _ = A 1 * Y * pauli 1 := by rw [hII', one_smul]
        rw [t1, t2, t3]; abel
      · dsimp only [Fin.mk_one, Fin.isValue]
        simp only [T, Matrix.mul_add, Matrix.add_mul]
        have t1 : A 1 * (A 0 * Y * pauli 0) * pauli 1 = A 2 * Y * pauli 2 := by
          calc A 1 * (A 0 * Y * pauli 0) * pauli 1 = (A 1 * A 0) * Y * (pauli 0 * pauli 1) := by
                simp only [Matrix.mul_assoc]
            _ = ((-Complex.I) • A 2) * Y * (Complex.I • pauli 2) := by rw [hA10, hs01]
            _ = ((-Complex.I) * Complex.I) • (A 2 * Y * pauli 2) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
            _ = A 2 * Y * pauli 2 := by rw [hII', one_smul]
        have t2 : A 1 * (A 1 * Y * pauli 1) * pauli 1 = Y := by
          calc A 1 * (A 1 * Y * pauli 1) * pauli 1 = (A 1 * A 1) * Y * (pauli 1 * pauli 1) := by
                simp only [Matrix.mul_assoc]
            _ = Y := by rw [hA11, hs11, Matrix.one_mul, Matrix.mul_one]
        have t3 : A 1 * (A 2 * Y * pauli 2) * pauli 1 = A 0 * Y * pauli 0 := by
          calc A 1 * (A 2 * Y * pauli 2) * pauli 1 = (A 1 * A 2) * Y * (pauli 2 * pauli 1) := by
                simp only [Matrix.mul_assoc]
            _ = (Complex.I • A 0) * Y * ((-Complex.I) • pauli 0) := by rw [hA12, hs21]
            _ = (Complex.I * (-Complex.I)) • (A 0 * Y * pauli 0) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
            _ = A 0 * Y * pauli 0 := by rw [hII, one_smul]
        rw [t1, t2, t3]; abel
      · change A 2 * T Y * pauli 2 = T Y
        simp only [T, Matrix.mul_add, Matrix.add_mul]
        have t1 : A 2 * (A 0 * Y * pauli 0) * pauli 2 = A 1 * Y * pauli 1 := by
          calc A 2 * (A 0 * Y * pauli 0) * pauli 2 = (A 2 * A 0) * Y * (pauli 0 * pauli 2) := by
                simp only [Matrix.mul_assoc]
            _ = (Complex.I • A 1) * Y * ((-Complex.I) • pauli 1) := by rw [hA20, hs02]
            _ = (Complex.I * (-Complex.I)) • (A 1 * Y * pauli 1) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
            _ = A 1 * Y * pauli 1 := by rw [hII, one_smul]
        have t2 : A 2 * (A 1 * Y * pauli 1) * pauli 2 = A 0 * Y * pauli 0 := by
          calc A 2 * (A 1 * Y * pauli 1) * pauli 2 = (A 2 * A 1) * Y * (pauli 1 * pauli 2) := by
                simp only [Matrix.mul_assoc]
            _ = ((-Complex.I) • A 0) * Y * (Complex.I • pauli 0) := by rw [hA21, hs12]
            _ = ((-Complex.I) * Complex.I) • (A 0 * Y * pauli 0) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
            _ = A 0 * Y * pauli 0 := by rw [hII', one_smul]
        have t3 : A 2 * (A 2 * Y * pauli 2) * pauli 2 = Y := by
          calc A 2 * (A 2 * Y * pauli 2) * pauli 2 = (A 2 * A 2) * Y * (pauli 2 * pauli 2) := by
                simp only [Matrix.mul_assoc]
            _ = Y := by rw [hA22, hs22, Matrix.one_mul, Matrix.mul_one]
        rw [t1, t2, t3]; abel
    have hsa : pauli a * pauli a = 1 := by fin_cases a <;> assumption
    calc A a * T Y = A a * T Y * (pauli a * pauli a) := by rw [hsa, Matrix.mul_one]
      _ = (A a * T Y * pauli a) * pauli a := by simp only [Matrix.mul_assoc]
      _ = T Y * pauli a := by rw [hconj]
  -- Trace of T on M₂(ℂ) is 4 ≠ 0, so some matrix unit E_{ab} has T(E_{ab}) ≠ 0
  let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun a b => Matrix.of fun i j => if i = a ∧ j = b then 1 else 0
  have htr : ∑ a : Fin 2, ∑ b : Fin 2, T (E a b) a b = 4 := by
    have htr_term : ∀ j : Fin 3,
        ∑ a : Fin 2, ∑ b : Fin 2, (A j * E a b * pauli j) a b = 0 := by
      intro j
      have hAj_tr : A j 0 0 + A j 1 1 = 0 := by
        simp [A, Fin.sum_univ_three, pauli]
      have hsj_tr : pauli j 0 0 + pauli j 1 1 = 0 := by
        fin_cases j <;> simp [pauli]
      have hcalc : ∑ a : Fin 2, ∑ b : Fin 2, (A j * E a b * pauli j) a b =
          (A j 0 0 + A j 1 1) * (pauli j 0 0 + pauli j 1 1) := by
        simp only [Fin.sum_univ_two, Matrix.mul_apply, E, Matrix.of_apply, and_self, ↓reduceIte,
          Fin.reduceEq, and_false, false_and]
        ring
      rw [hcalc, hAj_tr, zero_mul]
    simp only [T, Matrix.add_apply, Finset.sum_add_distrib, htr_term, add_zero]
    simp [E]
    norm_num
  obtain ⟨a₀, b₀, hM_ne⟩ : ∃ a₀ b₀ : Fin 2, T (E a₀ b₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ a : Fin 2, ∑ b : Fin 2, T (E a b) a b = 0 := by
      simp [hall]
    rw [h0] at htr
    norm_num at htr
  let M : Matrix (Fin 2) (Fin 2) ℂ := T (E a₀ b₀)
  have hM_inter : ∀ j : Fin 3, A j * M = M * pauli j := fun j => hT_inter j (E a₀ b₀)
  -- Show M.det ≠ 0: if M.det = 0 and M ≠ 0, ker M is 1D and invariant under σ₀, σ₂, impossible
  have hM_det : M.det ≠ 0 := by
    intro hdet0
    -- Columns of M are linearly dependent; pick v ≠ 0 with M *ᵥ v = 0
    have hker : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.mulVec v = 0 := by
      by_cases hc0 : M 0 0 = 0 ∧ M 1 0 = 0
      · refine ⟨![1, 0], by intro h; simpa using congr_fun h 0, ?_⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0.1, hc0.2]
      · by_cases h00 : M 0 0 ≠ 0
        · refine ⟨![-M 0 1, M 0 0], by intro h; exact h00 (by simpa using congr_fun h 1), ?_⟩
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Pi.zero_apply, Fin.mk_one, Fin.isValue]
            have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
              simpa [Matrix.det_fin_two] using hdet0
            linear_combination hd
        · push Not at h00
          have h10 : M 1 0 ≠ 0 := fun h => hc0 ⟨h00, h⟩
          refine ⟨![-M 1 1, M 1 0], by intro h; exact h10 (by simpa using congr_fun h 1), ?_⟩
          ext i; fin_cases i
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Pi.zero_apply, Fin.zero_eta, Fin.isValue]
            have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
              simpa [Matrix.det_fin_two] using hdet0
            linear_combination -hd
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    obtain ⟨v, hv_ne, hMv⟩ := hker
    have hMv2 : M.mulVec (pauli 2 |>.mulVec v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hM_inter 2, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
    -- Since σ₂ v = ![v 0, -v 1], v + σ₂ v = ![2 v 0, 0] and v - σ₂ v = ![0, 2 v 1] are in ker M.
    -- And σ₀ swaps the two coordinates, so BOTH e₀ and e₁ are in ker M!
    have hboth : M.mulVec ![1, 0] = 0 ∧ M.mulVec ![0, 1] = 0 := by
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hv_ne (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
      have h_add : M.mulVec ![2 * v 0, 0] = 0 := by
        have : ![2 * v 0, 0] = v + (pauli 2).mulVec v := by
          ext i; fin_cases i
          · simp [pauli, dotProduct, Fin.sum_univ_two]; ring
          · simp [pauli, dotProduct, Fin.sum_univ_two]
        rw [this, Matrix.mulVec_add, hMv, hMv2, add_zero]
      have h_sub : M.mulVec ![0, 2 * v 1] = 0 := by
        have : ![0, 2 * v 1] = v - (pauli 2).mulVec v := by
          ext i; fin_cases i
          · simp [pauli, dotProduct, Fin.sum_univ_two]
          · simp [pauli, dotProduct, Fin.sum_univ_two]; ring
        rw [this, Matrix.mulVec_sub, hMv, hMv2, sub_zero]
      rcases hv01 with h0 | h1
      · have he0 : M.mulVec ![1, 0] = 0 := by
          have : ![1, 0] = (2 * v 0)⁻¹ • ![2 * v 0, 0] := by
            ext i; fin_cases i
            · simp; field_simp [h0]
            · simp
          rw [this, Matrix.mulVec_smul, h_add, smul_zero]
        have he1 : M.mulVec ![0, 1] = 0 := by
          have : ![0, 1] = (pauli 0).mulVec ![1, 0] := by
            ext i; fin_cases i <;> simp [pauli]
          rw [this, Matrix.mulVec_mulVec, ← hM_inter 0, ← Matrix.mulVec_mulVec, he0,
            Matrix.mulVec_zero]
        exact ⟨he0, he1⟩
      · have he1 : M.mulVec ![0, 1] = 0 := by
          have : ![0, 1] = (2 * v 1)⁻¹ • ![0, 2 * v 1] := by
            ext i; fin_cases i
            · simp
            · simp; field_simp [h1]
          rw [this, Matrix.mulVec_smul, h_sub, smul_zero]
        have he0 : M.mulVec ![1, 0] = 0 := by
          have : ![1, 0] = (pauli 0).mulVec ![0, 1] := by
            ext i; fin_cases i <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [this, Matrix.mulVec_mulVec, ← hM_inter 0, ← Matrix.mulVec_mulVec, he1,
            Matrix.mulVec_zero]
        exact ⟨he0, he1⟩
    apply hM_ne
    ext i j
    fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hboth.1 i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hboth.2 i
  -- Scale M by c⁻¹ where c^2 = M.det to get X ∈ SL₂(ℂ)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq M.det (by norm_num : 0 < 2)
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hc; exact hM_det hc.symm
  refine ⟨c⁻¹ • M, ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, ← hc]
    field_simp [hc_ne]
  · intro j
    rw [Matrix.mul_smul, Matrix.smul_mul, hM_inter j]

/-- Kronecker product of two $2 \times 2$ complex matrices. -/
private def kronMat (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

private lemma kronMat_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma kronMat_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kronMat, Matrix.conjTranspose_apply]

private lemma kronMat_one :
    kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [kronMat]

private lemma kronMat_mulVec_vec (A B M : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronMat A B).mulVec (fun p => M p.1 p.2) = fun p => (A * M * Bᵀ) p.1 p.2 := by
  ext ⟨i₁, i₂⟩
  simp only [kronMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma partialTranspose_kron_conj (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTranspose (kronMat A B * M * (kronMat A B)ᴴ) =
      kronMat A (B.map (starRingEnd ℂ)) * partialTranspose M *
        (kronMat A (B.map (starRingEnd ℂ)))ᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [partialTranspose, kronMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, RCLike.star_def, Fintype.sum_prod_type, Fin.sum_univ_two, map_mul,
    starRingEnd_self_apply]
  ring

/-- The four Bell basis matrices: $\sigma_0, \sigma_1, \sigma_2, I_2$. -/
private def bellMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => pauli 0
  | ⟨1, _⟩ => pauli 1
  | ⟨2, _⟩ => pauli 2
  | ⟨3, _⟩ => 1

/-- The four orthonormal Bell states $|e_k\rangle = \frac{1}{\sqrt{2}} \operatorname{vec}(\text{bellMat } k)$. -/
private noncomputable def bellVec (k : Fin 4) : Fin 2 × Fin 2 → ℂ :=
  fun p => ((Real.sqrt 2 : ℂ)⁻¹) * bellMat k p.1 p.2

private lemma bellVec_orthonormal (j k : Fin 4) :
    star (bellVec j) ⬝ᵥ bellVec k = if j = k then 1 else 0 := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [this]
  fin_cases j <;> fin_cases k <;>
    simp [bellVec, bellMat, pauli, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    (ring_nf; rw [h2]; norm_num)

private lemma bellVec_completeness :
    ∑ k : Fin 4, Matrix.vecMulVec (bellVec k) (star (bellVec k)) = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [this]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.sum_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply, bellVec, bellMat, pauli] <;>
    (ring_nf; rw [h2]; norm_num)

/-- Normal form for a rank-3 positive semidefinite operator $P$ annihilating an entangled
vector $\psi$: $P = N (A \otimes B) (\sum_{i=0}^2 p_i |e_i\rangle\langle e_i|) (A \otimes B)^\dagger$
and $\psi = c_0 ((A^\dagger)^{-1} \otimes (B^\dagger)^{-1}) |e_3\rangle$ with $A, B \in SL_2(\mathbb{C})$
and $p_1 = \max(p_0, p_1, p_2)$. -/
private lemma normal_form_rank3
    (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ψ : Fin 2 × Fin 2 → ℂ)
    (hP : P.PosSemidef)
    (hPψ : P.mulVec ψ = 0)
    (hPpos : ∀ w : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ w = 0 → w ≠ 0 →
      0 < (star w ⬝ᵥ P.mulVec w).re)
    (hψ_norm : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1)
    (hψ_ent : ψ (0, 0) * ψ (1, 1) ≠ ψ (0, 1) * ψ (1, 0)) :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (N : ℝ) (p : Fin 3 → ℝ) (c₀ : ℂ),
      A.det = 1 ∧ B.det = 1 ∧ 0 < N ∧ (∀ i, 0 < p i) ∧
      p 0 + p 1 + p 2 = 1 ∧ p 0 ≤ p 1 ∧ p 2 ≤ p 1 ∧ c₀ ≠ 0 ∧
      P = (N : ℂ) • (kronMat A B *
        (∑ i : Fin 3, (p i : ℂ) •
          Matrix.vecMulVec (bellVec i.castSucc) (star (bellVec i.castSucc))) *
        (kronMat A B)ᴴ) ∧
      ψ = c₀ • (kronMat Aᴴ.adjugate Bᴴ.adjugate).mulVec (bellVec 3) := by
  -- Step 1: Write ψ = c₀ • (A₀ ⊗ I) |e₃⟩ with A₀ ∈ SL₂(ℂ)
  let Mψ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => ψ (i, j)
  have hMψ_det : Mψ.det ≠ 0 := by
    rw [Matrix.det_fin_two]; exact sub_ne_zero.mpr hψ_ent
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (2 * Mψ.det) (by norm_num : 0 < 2)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hc₀
    exact mul_ne_zero two_ne_zero hMψ_det hc₀.symm
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ) * c₀⁻¹) • Mψ
  have hA₀_det : A₀.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_pow, hsq2, inv_pow, hc₀]
    have h2m : 2 * Mψ.det ≠ 0 := mul_ne_zero two_ne_zero hMψ_det
    field_simp [h2m]
  have hA₀_e3 : c₀ • (kronMat A₀ 1).mulVec (bellVec 3) = ψ := by
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext ⟨i, j⟩
    have hmul : (kronMat A₀ 1).mulVec (bellVec 3) =
        ((Real.sqrt 2 : ℂ)⁻¹) • fun p : Fin 2 × Fin 2 => (A₀ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) p.1 p.2 := by
      have hbv : bellVec 3 = ((Real.sqrt 2 : ℂ)⁻¹) • fun p : Fin 2 × Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 := by
        ext p; rfl
      rw [hbv, Matrix.mulVec_smul, kronMat_mulVec_vec]
    rw [hmul]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.transpose_one, Matrix.mul_one]
    change c₀ * ((Real.sqrt 2 : ℂ)⁻¹ * (((Real.sqrt 2 : ℂ) * c₀⁻¹) * ψ (i, j))) = ψ (i, j)
    field_simp [hc₀_ne, hsq2_ne]
  -- Step 2: Set P₁ = (A₀ ⊗ I)ᴴ * P * (A₀ ⊗ I), which annihilates e₃ and is > 0 on e₃⊥
  let P₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (kronMat A₀ 1)ᴴ * P * kronMat A₀ 1
  have hP₁_psd : P₁.PosSemidef := hP.conjTranspose_mul_mul_same (kronMat A₀ 1)
  have hP₁_e3 : P₁.mulVec (bellVec 3) = 0 := by
    have h1 : (kronMat A₀ 1).mulVec (bellVec 3) = c₀⁻¹ • ψ := by
      rw [← hA₀_e3, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
    simp only [P₁, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, hPψ, smul_zero,
      Matrix.mulVec_zero]
  have hP₁_pos : ∀ w : Fin 2 × Fin 2 → ℂ, star (bellVec 3) ⬝ᵥ w = 0 → w ≠ 0 →
      0 < (star w ⬝ᵥ P₁.mulVec w).re := by
    intro w hperp hw
    let v := (kronMat A₀ 1).mulVec w
    have hψ_dot : star ψ ⬝ᵥ ψ = 1 := by
      have hsum : star ψ ⬝ᵥ ψ = ((∑ p, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.conj_mul']
      rw [hsum, hψ_norm]; simp
    let vperp := v - (star ψ ⬝ᵥ v) • ψ
    have hvperp_orth : star ψ ⬝ᵥ vperp = 0 := by
      simp [vperp, dotProduct_sub, dotProduct_smul, hψ_dot]
    have hvperp_ne : vperp ≠ 0 := by
      intro h0
      have hv_eq : v = (star ψ ⬝ᵥ v) • ψ := sub_eq_zero.mp h0
      -- Apply (A₀⁻¹ ⊗ I) to both sides
      have hA₀_inv : A₀.adjugate * A₀ = 1 := by rw [Matrix.adjugate_mul, hA₀_det, one_smul]
      have hK_inv : kronMat A₀.adjugate 1 * kronMat A₀ 1 = 1 := by
        rw [kronMat_mul, hA₀_inv, Matrix.one_mul, kronMat_one]
      have hw_eq : w = ((star ψ ⬝ᵥ v) * c₀) • bellVec 3 := by
        have h1 : (kronMat A₀.adjugate 1).mulVec v = w := by
          simp only [v, Matrix.mulVec_mulVec, hK_inv, Matrix.one_mulVec]
        have h2 : (kronMat A₀.adjugate 1).mulVec ψ = c₀ • bellVec 3 := by
          rw [← hA₀_e3, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hK_inv, Matrix.one_mulVec]
        conv_lhs => rw [← h1, hv_eq, Matrix.mulVec_smul, h2, smul_smul]
      have he3_dot : star (bellVec 3) ⬝ᵥ bellVec 3 = 1 := by
        simpa using bellVec_orthonormal 3 3
      rw [hw_eq, dotProduct_smul, he3_dot, smul_eq_mul, mul_one] at hperp
      rw [hperp, zero_smul] at hw_eq
      exact hw hw_eq
    have hquad : star w ⬝ᵥ P₁.mulVec w = star vperp ⬝ᵥ P.mulVec vperp := by
      have h1 : star w ⬝ᵥ P₁.mulVec w = star v ⬝ᵥ P.mulVec v := by
        simp only [P₁, v, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.star_mulVec]
      rw [h1]
      have hP_herm := hP.isHermitian
      have hψP : star ψ ᵥ* P = 0 := by
        have := congrArg star hPψ
        rw [Matrix.star_mulVec, hP_herm.eq, star_zero] at this
        exact this
      have hψPv : star ψ ⬝ᵥ P.mulVec v = 0 := by
        rw [Matrix.dotProduct_mulVec, hψP, zero_dotProduct]
      dsimp only [vperp]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPψ, smul_zero, sub_zero,
        star_sub, star_smul, sub_dotProduct, smul_dotProduct, hψPv,
        smul_zero, sub_zero]
    rw [hquad]
    exact hPpos vperp hvperp_orth hvperp_ne
  -- Step 3: Form 3×3 matrix H₀ of P₁ in {e₀, e₁, e₂} and diagonalize by R ∈ SO(3, ℂ)
  let H₀ : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    star (bellVec i.castSucc) ⬝ᵥ P₁.mulVec (bellVec j.castSucc)
  have hH₀_herm : H₀.IsHermitian := by
    ext i j
    simp only [H₀]
    have hP₁h := hP₁_psd.isHermitian
    calc (starRingEnd ℂ) (star (bellVec j.castSucc) ⬝ᵥ P₁.mulVec (bellVec i.castSucc))
        = star (P₁.mulVec (bellVec i.castSucc)) ⬝ᵥ bellVec j.castSucc := by
            simp [dotProduct, mul_comm]
      _ = (star (bellVec i.castSucc) ᵥ* P₁ᴴ) ⬝ᵥ bellVec j.castSucc := by rw [Matrix.star_mulVec]
      _ = star (bellVec i.castSucc) ⬝ᵥ P₁.mulVec (bellVec j.castSucc) := by
            rw [hP₁h.eq, Matrix.dotProduct_mulVec]
  have hH₀_pos : ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H₀.mulVec v).re := by
    intro v hv
    let w : Fin 2 × Fin 2 → ℂ := ∑ j : Fin 3, v j • bellVec j.castSucc
    have hw_perp : star (bellVec 3) ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
      simp [bellVec_orthonormal, this.symm]
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv; ext i
      have hi : star (bellVec i.castSucc) ⬝ᵥ w = v i := by
        simp only [w, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [bellVec_orthonormal]
        · intro j _ hji
          have : i.castSucc ≠ j.castSucc := fun h => hji (Fin.castSucc_injective 3 h).symm
          simp [bellVec_orthonormal, this]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h0, dotProduct_zero] at hi
      exact hi.symm
    have hquad : star v ⬝ᵥ H₀.mulVec v = star w ⬝ᵥ P₁.mulVec w := by
      calc star v ⬝ᵥ H₀.mulVec v
          = ∑ i : Fin 3, star (v i) * ∑ j : Fin 3, H₀ i j * v j := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        _ = ∑ i : Fin 3, ∑ j : Fin 3,
              star (v i) * (v j * (star (bellVec i.castSucc) ⬝ᵥ P₁.mulVec (bellVec j.castSucc))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [H₀]; ring
        _ = star w ⬝ᵥ P₁.mulVec w := by
              simp only [w, Matrix.mulVec_sum, Matrix.mulVec_smul, star_sum, star_smul,
                sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    exact hP₁_pos w hw_perp hw_ne
  obtain ⟨R, d, hR_orth, hR_det, hd_pos, hd01, hd21, hR_diag⟩ :=
    diag_posDef_by_SO3C H₀ hH₀_herm hH₀_pos
  -- Step 4: Lift Rᴴ ∈ SO(3, ℂ) to X ∈ SL₂(ℂ)
  have hRh_orth : Rᴴ * Rᴴᵀ = 1 := by
    have hR_orth' : Rᵀ * R = 1 := mul_eq_one_comm.mp hR_orth
    have := congrArg (Matrix.map · (starRingEnd ℂ)) hR_orth'
    have hmap_mul : (Rᵀ * R).map (starRingEnd ℂ) = Rᵀ.map (starRingEnd ℂ) * R.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.mul_apply]
    have h1 : Rᵀ.map (starRingEnd ℂ) = Rᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def]
    have h2 : R.map (starRingEnd ℂ) = Rᴴᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def]
    rw [hmap_mul, h1, h2] at this
    simpa [Matrix.map_one] using this
  have hRh_det : Rᴴ.det = 1 := by
    rw [Matrix.det_conjTranspose, hR_det, star_one]
  obtain ⟨X, hX_det, hX_inter⟩ := lift_SO3C_to_SL2C Rᴴ hRh_orth hRh_det
  -- Step 5: L_X = X ⊗ X.adjugateᵀ fixes e₃ and maps e_j to ∑ k, Rᴴ k j • e_k
  let LX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := kronMat X X.adjugateᵀ
  have hX_inv : X * X.adjugate = 1 := by rw [Matrix.mul_adjugate, hX_det, one_smul]
  have hX_inv' : X.adjugate * X = 1 := by rw [Matrix.adjugate_mul, hX_det, one_smul]
  have hLX_e3 : LX.mulVec (bellVec 3) = bellVec 3 := by
    have hbv : bellVec 3 = ((Real.sqrt 2 : ℂ)⁻¹) • fun p : Fin 2 × Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 := by
      ext p; rfl
    rw [hbv, Matrix.mulVec_smul, kronMat_mulVec_vec, Matrix.transpose_transpose, Matrix.mul_one, hX_inv]
  have hLX_ej : ∀ j : Fin 3, LX.mulVec (bellVec j.castSucc) =
      ∑ k : Fin 3, Rᴴ k j • bellVec k.castSucc := by
    intro j
    have hX_conj : X * pauli j * X.adjugate = ∑ k : Fin 3, Rᴴ k j • pauli k := by
      rw [← hX_inter j, Matrix.mul_assoc, hX_inv, Matrix.mul_one]
    have hbv : bellVec j.castSucc = ((Real.sqrt 2 : ℂ)⁻¹) • fun p : Fin 2 × Fin 2 => (pauli j) p.1 p.2 := by
      ext p; fin_cases j <;> rfl
    rw [hbv, Matrix.mulVec_smul, kronMat_mulVec_vec, Matrix.transpose_transpose, hX_conj]
    ext ⟨a, b⟩
    simp only [Pi.smul_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : bellVec k.castSucc (a, b) = (Real.sqrt 2 : ℂ)⁻¹ * pauli k a b := by
      fin_cases k <;> rfl
    rw [hk]; ring
  -- Therefore LXᴴ * P₁ * LX = ∑ j : Fin 3, d j • |e_j⟩⟨e_j|
  have hdiag_P1 : LXᴴ * P₁ * LX =
      ∑ j : Fin 3, (d j : ℂ) •
        Matrix.vecMulVec (bellVec j.castSucc) (star (bellVec j.castSucc)) := by
    -- Check matrix elements in the orthonormal Bell basis {e₀, e₁, e₂, e₃}
    let Q := LXᴴ * P₁ * LX
    let Dmat := ∑ j : Fin 3, (d j : ℂ) •
      Matrix.vecMulVec (bellVec j.castSucc) (star (bellVec j.castSucc))
    have hmat_eq : ∀ a b : Fin 4, star (bellVec a) ⬝ᵥ Q.mulVec (bellVec b) =
        star (bellVec a) ⬝ᵥ Dmat.mulVec (bellVec b) := by
      intro a b
      -- Evaluate RHS on Bell basis
      have hRHS : star (bellVec a) ⬝ᵥ Dmat.mulVec (bellVec b) =
          Fin.lastCases 0 (fun j => if a = j.castSucc then (d j : ℂ) else 0) b := by
        simp only [Dmat, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
          dotProduct_sum, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          smul_eq_mul]
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
          simp [bellVec_orthonormal, hne]
        · rw [Finset.sum_eq_single b']
          · simp [bellVec_orthonormal]
          · intro j _ hjb
            have hne : j.castSucc ≠ b'.castSucc := fun h => hjb (Fin.castSucc_injective 3 h)
            simp [bellVec_orthonormal, hne]
          · intro hb; exact absurd (Finset.mem_univ b') hb
      rw [hRHS]
      -- Evaluate LHS on Bell basis
      have hQ_e3 : Q.mulVec (bellVec 3) = 0 := by
        simp only [Q, ← Matrix.mulVec_mulVec, hLX_e3, hP₁_e3, Matrix.mulVec_zero]
      have hQ_herm : Qᴴ = Q := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hP₁_psd.isHermitian.eq, Matrix.mul_assoc]
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · simp only [Fin.lastCases_last]
        change star (bellVec a) ⬝ᵥ Q.mulVec (bellVec 3) = 0
        rw [hQ_e3, dotProduct_zero]
      · simp only [Fin.lastCases_castSucc]
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · have hne : Fin.last 3 ≠ b'.castSucc := by fin_cases b' <;> decide
          simp only [hne, ↓reduceIte]
          change star (bellVec 3) ⬝ᵥ Q.mulVec (bellVec b'.castSucc) = 0
          have h1 : star (bellVec 3) ⬝ᵥ Q.mulVec (bellVec b'.castSucc) =
              (starRingEnd ℂ) (star (bellVec b'.castSucc) ⬝ᵥ Q.mulVec (bellVec 3)) := by
            calc star (bellVec 3) ⬝ᵥ Q.mulVec (bellVec b'.castSucc)
                = (star (bellVec 3) ᵥ* Qᴴ) ⬝ᵥ bellVec b'.castSucc := by
                    rw [hQ_herm, Matrix.dotProduct_mulVec]
              _ = star (Q.mulVec (bellVec 3)) ⬝ᵥ bellVec b'.castSucc := by rw [Matrix.star_mulVec]
              _ = (starRingEnd ℂ) (star (bellVec b'.castSucc) ⬝ᵥ Q.mulVec (bellVec 3)) := by
                    simp [dotProduct, mul_comm]
          rw [h1, hQ_e3, dotProduct_zero, map_zero]
        · have hcalc : star (bellVec a'.castSucc) ⬝ᵥ Q.mulVec (bellVec b'.castSucc) =
              (R * H₀ * Rᴴ) a' b' := by
            have h1 : star (bellVec a'.castSucc) ⬝ᵥ Q.mulVec (bellVec b'.castSucc) =
                star (LX.mulVec (bellVec a'.castSucc)) ⬝ᵥ P₁.mulVec (LX.mulVec (bellVec b'.castSucc)) := by
              simp only [Q, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.star_mulVec]
            rw [h1, hLX_ej a', hLX_ej b']
            simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, star_sum, star_smul,
              sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
              Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
              starRingEnd_self_apply]
            calc ∑ x : Fin 3, (starRingEnd ℂ) (R b' x) *
                    ∑ x_1 : Fin 3, R a' x_1 * (star (bellVec x_1.castSucc) ⬝ᵥ P₁.mulVec (bellVec x.castSucc))
                = ∑ x : Fin 3, (∑ x_1 : Fin 3, R a' x_1 * H₀ x_1 x) * (starRingEnd ℂ) (R b' x) := by
                    refine Finset.sum_congr rfl fun x _ => by simp only [H₀]; ring
              _ = ∑ j : Fin 3, (∑ i : Fin 3, R a' i * H₀ i j) * (starRingEnd ℂ) (R b' j) := rfl
          rw [hcalc, hR_diag, Matrix.diagonal_apply]
          by_cases hab : a' = b'
          · subst hab; simp
          · have hne : a'.castSucc ≠ b'.castSucc := fun h => hab (Fin.castSucc_injective 3 h)
            simp [hab, hne]
    -- Use Bell basis completeness: M = (∑_a |e_a⟩⟨e_a|) M (∑_b |e_b⟩⟨e_b|)
    have hproj : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        M = ∑ a : Fin 4, ∑ b : Fin 4,
          (star (bellVec a) ⬝ᵥ M.mulVec (bellVec b)) •
            Matrix.vecMulVec (bellVec a) (star (bellVec b)) := by
      intro M
      calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (∑ a : Fin 4, Matrix.vecMulVec (bellVec a) (star (bellVec a))) * M *
            (∑ b : Fin 4, Matrix.vecMulVec (bellVec b) (star (bellVec b))) := by
              rw [bellVec_completeness]
        _ = ∑ a : Fin 4, ∑ b : Fin 4,
            Matrix.vecMulVec (bellVec a) (star (bellVec a)) * M *
              Matrix.vecMulVec (bellVec b) (star (bellVec b)) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
        _ = ∑ a : Fin 4, ∑ b : Fin 4,
            (star (bellVec a) ⬝ᵥ M.mulVec (bellVec b)) •
              Matrix.vecMulVec (bellVec a) (star (bellVec b)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              ext i j
              simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
                Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    change Q = Dmat
    rw [hproj Q, hproj Dmat]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hmat_eq a b]
  -- Step 6: Extract A, B ∈ SL₂(ℂ), N = d₀ + d₁ + d₂, p_i = d_i / N
  let F₁ : Matrix (Fin 2) (Fin 2) ℂ := A₀ * X
  let F₂ : Matrix (Fin 2) (Fin 2) ℂ := X.adjugateᵀ
  have hF₁_det : F₁.det = 1 := by rw [Matrix.det_mul, hA₀_det, hX_det, one_mul]
  have hF₂_det : F₂.det = 1 := by
    rw [Matrix.det_transpose, Matrix.det_adjugate, hX_det, one_pow]
  let A : Matrix (Fin 2) (Fin 2) ℂ := F₁ᴴ.adjugate
  let B : Matrix (Fin 2) (Fin 2) ℂ := F₂ᴴ.adjugate
  have hA_det : A.det = 1 := by
    rw [Matrix.det_adjugate, Matrix.det_conjTranspose, hF₁_det, star_one, one_pow]
  have hB_det : B.det = 1 := by
    rw [Matrix.det_adjugate, Matrix.det_conjTranspose, hF₂_det, star_one, one_pow]
  have hA_F1 : A * F₁ᴴ = 1 := by
    rw [Matrix.adjugate_mul, Matrix.det_conjTranspose, hF₁_det, star_one, one_smul]
  have hB_F2 : B * F₂ᴴ = 1 := by
    rw [Matrix.adjugate_mul, Matrix.det_conjTranspose, hF₂_det, star_one, one_smul]
  have hF1_Ah : F₁ * Aᴴ = 1 := by
    have := congrArg Matrix.conjTranspose hA_F1
    simpa [Matrix.conjTranspose_mul] using this
  have hF2_Bh : F₂ * Bᴴ = 1 := by
    have := congrArg Matrix.conjTranspose hB_F2
    simpa [Matrix.conjTranspose_mul] using this
  have hAh_adj : Aᴴ.adjugate = F₁ := by
    have h1 : Aᴴ.adjugate * Aᴴ = 1 := by
      rw [Matrix.adjugate_mul, Matrix.det_conjTranspose, hA_det, star_one, one_smul]
    calc Aᴴ.adjugate = Aᴴ.adjugate * (Aᴴ * F₁) := by
            rw [mul_eq_one_comm.mp hF1_Ah, Matrix.mul_one]
      _ = (Aᴴ.adjugate * Aᴴ) * F₁ := by rw [Matrix.mul_assoc]
      _ = F₁ := by rw [h1, Matrix.one_mul]
  have hBh_adj : Bᴴ.adjugate = F₂ := by
    have h1 : Bᴴ.adjugate * Bᴴ = 1 := by
      rw [Matrix.adjugate_mul, Matrix.det_conjTranspose, hB_det, star_one, one_smul]
    calc Bᴴ.adjugate = Bᴴ.adjugate * (Bᴴ * F₂) := by
            rw [mul_eq_one_comm.mp hF2_Bh, Matrix.mul_one]
      _ = (Bᴴ.adjugate * Bᴴ) * F₂ := by rw [Matrix.mul_assoc]
      _ = F₂ := by rw [h1, Matrix.one_mul]
  let N : ℝ := d 0 + d 1 + d 2
  have hN_pos : 0 < N := by linarith [hd_pos 0, hd_pos 1, hd_pos 2]
  let p : Fin 3 → ℝ := fun i => d i / N
  refine ⟨A, B, N, p, c₀, hA_det, hB_det, hN_pos, fun i => div_pos (hd_pos i) hN_pos, ?_, ?_, ?_,
    hc₀_ne, ?_, ?_⟩
  · simp only [p]; field_simp [hN_pos.ne']; ring
  · exact div_le_div_of_nonneg_right hd01 hN_pos.le
  · exact div_le_div_of_nonneg_right hd21 hN_pos.le
  · -- P = N • (A ⊗ B) (∑ p_i |e_i⟩⟨e_i|) (A ⊗ B)ᴴ
    have hN_sum : (N : ℂ) • (∑ i : Fin 3, (p i : ℂ) •
        Matrix.vecMulVec (bellVec i.castSucc) (star (bellVec i.castSucc))) =
        ∑ i : Fin 3, (d i : ℂ) •
          Matrix.vecMulVec (bellVec i.castSucc) (star (bellVec i.castSucc)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      have hreal : N * p i = d i := mul_div_cancel₀ (d i) hN_pos.ne'
      exact_mod_cast hreal
    have hK_prod : kronMat A B * (kronMat F₁ F₂)ᴴ = 1 := by
      rw [kronMat_conjTranspose, kronMat_mul, hA_F1, hB_F2, kronMat_one]
    have hK_prod' : kronMat F₁ F₂ * (kronMat A B)ᴴ = 1 := by
      rw [kronMat_conjTranspose, kronMat_mul, hF1_Ah, hF2_Bh, kronMat_one]
    have hF_eq : kronMat F₁ F₂ = kronMat A₀ 1 * LX := by
      simp only [F₁, F₂, LX, kronMat_mul, Matrix.one_mul]
    have hconj_P : (kronMat F₁ F₂)ᴴ * P * kronMat F₁ F₂ =
        ∑ i : Fin 3, (d i : ℂ) •
          Matrix.vecMulVec (bellVec i.castSucc) (star (bellVec i.castSucc)) := by
      rw [hF_eq, Matrix.conjTranspose_mul]
      simpa only [P₁, Matrix.mul_assoc] using hdiag_P1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hN_sum, ← hconj_P]
    calc P = 1 * P * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (kronMat A B * (kronMat F₁ F₂)ᴴ) * P * (kronMat F₁ F₂ * (kronMat A B)ᴴ) := by
            rw [hK_prod, hK_prod']
      _ = kronMat A B * ((kronMat F₁ F₂)ᴴ * P * kronMat F₁ F₂) * (kronMat A B)ᴴ := by
            simp only [Matrix.mul_assoc]
  · -- ψ = c₀ • (Aᴴ.adjugate ⊗ Bᴴ.adjugate) |e₃⟩
    rw [hAh_adj, hBh_adj]
    have hF_eq : kronMat F₁ F₂ = kronMat A₀ 1 * LX := by
      simp only [F₁, F₂, LX, kronMat_mul, Matrix.one_mul]
    rw [hF_eq, ← Matrix.mulVec_mulVec, hLX_e3, hA₀_e3]

/-! ### Part 5: Binegativity positivity for rank-3 normal form and main theorem -/

/-- The 4×4 two-qubit SWAP operator $V(|i,j\rangle) = |j,i\rangle$. -/
private def swapMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

private lemma swapMat_isHermitian : swapMat.IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, swapMat]
  by_cases h : j₁ = i₂ ∧ j₂ = i₁
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i₁ = j₂ ∧ i₂ = j₁) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

private lemma swapMat_unitary_conj (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (kronMat U U)ᴴ * swapMat * kronMat U U = swapMat := by
  have hdot : ∀ a b : Fin 2, ∑ k : Fin 2, star (U k a) * U k b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hU a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kronMat, swapMat,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  have hsum :
      ∑ x : Fin 2, ∑ y : Fin 2,
        (∑ z : Fin 2, ∑ w : Fin 2,
          if z = y ∧ w = x then star (U z a₁ * U w a₂) else 0) *
        (U x b₁ * U y b₂) =
      (∑ x : Fin 2, star (U x a₂) * U x b₁) * (∑ y : Fin 2, star (U y a₁) * U y b₂) := by
    simp [Fin.sum_univ_two, star_mul']
    ring
  rw [hsum, hdot a₂ b₁, hdot a₁ b₂]
  by_cases h1 : a₁ = b₂ <;> by_cases h2 : a₂ = b₁ <;> simp [h1, h2]

private lemma partialTranspose_bellProj3 :
    partialTranspose (Matrix.vecMulVec (bellVec 3) (star (bellVec 3))) =
      (2 : ℂ)⁻¹ • swapMat := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [this]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [partialTranspose, Matrix.vecMulVec_apply, bellVec, bellMat, swapMat] <;>
    (ring_nf; rw [h2]; norm_num)

private lemma partialTranspose_bell_diag (p : Fin 3 → ℝ) (hp : p 0 + p 1 + p 2 = 1) :
    partialTranspose (∑ i : Fin 3, (p i : ℂ) •
        Matrix.vecMulVec (bellVec i.castSucc) (star (bellVec i.castSucc))) =
      ((1 / 2 - p 2 : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 0) (star (bellVec 0)) +
      ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 1) (star (bellVec 1)) +
      ((1 / 2 - p 0 : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 2) (star (bellVec 2)) +
      ((1 / 2 - p 1 : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 3) (star (bellVec 3)) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [this]
  have h2' : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by rw [← sq, h2]
  have h2I : ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ := by
    ring_nf; rw [h2, Complex.I_sq]; ring
  have hpC : (p 0 : ℂ) + (p 1 : ℂ) + (p 2 : ℂ) = 1 := by exact_mod_cast hp
  have hp2 : (p 2 : ℂ) = 1 - (p 0 : ℂ) - (p 1 : ℂ) := by linear_combination hpC
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [partialTranspose, Matrix.sum_apply, Fin.sum_univ_three, Matrix.vecMulVec_apply,
      bellVec, bellMat, pauli, hp2, h2', h2I] <;> ring

/-- Minkowski-type trace lower bound: for positive definite Hermitian $C, D \in SL_2(\mathbb{C})$,
$\langle e_3 | (C \otimes D) V (C \otimes D) | e_3 \rangle \ge 1$. -/
private lemma swap_bell3_quad_ge_one
    (C D : Matrix (Fin 2) (Fin 2) ℂ)
    (hCh : C.IsHermitian) (hDh : D.IsHermitian)
    (hC00 : 0 < (C 0 0).re) (hD00 : 0 < (D 0 0).re)
    (hCdet : C.det = 1) (hDdet : D.det = 1) :
    1 ≤ (star (bellVec 3) ⬝ᵥ
      (kronMat C D * swapMat * kronMat C D).mulVec (bellVec 3)).re := by
  -- Extract Pauli real coordinates for C and D
  have hC00_im : (C 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hCh.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hC11_im : (C 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hCh.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hC10 : C 1 0 = star (C 0 1) := by
    have h := congrFun (congrFun hCh.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hD00_im : (D 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hDh.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hD11_im : (D 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hDh.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hD10 : D 1 0 = star (D 0 1) := by
    have h := congrFun (congrFun hDh.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  set c0 : ℝ := ((C 0 0).re + (C 1 1).re) / 2
  set c1 : ℝ := (C 0 1).re
  set c2 : ℝ := -(C 0 1).im
  set c3 : ℝ := ((C 0 0).re - (C 1 1).re) / 2
  set d0 : ℝ := ((D 0 0).re + (D 1 1).re) / 2
  set d1 : ℝ := (D 0 1).re
  set d2 : ℝ := -(D 0 1).im
  set d3 : ℝ := ((D 0 0).re - (D 1 1).re) / 2
  have hC00_eq : C 0 0 = ((c0 + c3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c0, c3, hC00_im]; ring
  have hC11_eq : C 1 1 = ((c0 - c3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c0, c3, hC11_im]; ring
  have hC01_eq : C 0 1 = (c1 : ℂ) - Complex.I * (c2 : ℂ) := by
    apply Complex.ext <;> simp [c1, c2]
  have hC10_eq : C 1 0 = (c1 : ℂ) + Complex.I * (c2 : ℂ) := by
    rw [hC10]; apply Complex.ext <;> simp [c1, c2]
  have hD00_eq : D 0 0 = ((d0 + d3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [d0, d3, hD00_im]; ring
  have hD11_eq : D 1 1 = ((d0 - d3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [d0, d3, hD11_im]; ring
  have hD01_eq : D 0 1 = (d1 : ℂ) - Complex.I * (d2 : ℂ) := by
    apply Complex.ext <;> simp [d1, d2]
  have hD10_eq : D 1 0 = (d1 : ℂ) + Complex.I * (d2 : ℂ) := by
    rw [hD10]; apply Complex.ext <;> simp [d1, d2]
  have hC_hyp : c0 ^ 2 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2 = 1 := by
    have h := congrArg Complex.re hCdet
    rw [Matrix.det_fin_two, hC00_eq, hC11_eq, hC01_eq, hC10_eq] at h
    simp at h; linarith
  have hD_hyp : d0 ^ 2 - d1 ^ 2 - d2 ^ 2 - d3 ^ 2 = 1 := by
    have h := congrArg Complex.re hDdet
    rw [Matrix.det_fin_two, hD00_eq, hD11_eq, hD01_eq, hD10_eq] at h
    simp at h; linarith
  have hc0_pos : 0 < c0 := by
    have hc03 : c0 + c3 = (C 0 0).re := by dsimp only [c0, c3]; ring
    have hc03' : c0 - c3 = (C 1 1).re := by dsimp only [c0, c3]; ring
    have hprod : (C 0 0).re * (C 1 1).re = 1 + c1 ^ 2 + c2 ^ 2 := by
      rw [← hc03, ← hc03']; linarith [hC_hyp, show (c0 + c3) * (c0 - c3) = c0 ^ 2 - c3 ^ 2 by ring]
    have hC11_pos : 0 < (C 1 1).re := by nlinarith [sq_nonneg c1, sq_nonneg c2]
    dsimp only [c0]; linarith
  have hd0_pos : 0 < d0 := by
    have hd03 : d0 + d3 = (D 0 0).re := by dsimp only [d0, d3]; ring
    have hd03' : d0 - d3 = (D 1 1).re := by dsimp only [d0, d3]; ring
    have hprod : (D 0 0).re * (D 1 1).re = 1 + d1 ^ 2 + d2 ^ 2 := by
      rw [← hd03, ← hd03']; linarith [hD_hyp, show (d0 + d3) * (d0 - d3) = d0 ^ 2 - d3 ^ 2 by ring]
    have hD11_pos : 0 < (D 1 1).re := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    dsimp only [d0]; linarith
  -- Compute the quadratic form via w := (C ⊗ D) |e₃⟩ so only 4 terms are expanded
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [this]
  let w : Fin 2 × Fin 2 → ℂ := (kronMat C D).mulVec (bellVec 3)
  have hCD_h : (kronMat C D)ᴴ = kronMat C D := by
    rw [kronMat_conjTranspose, hCh.eq, hDh.eq]
  have hquad_w : star (bellVec 3) ⬝ᵥ
      (kronMat C D * swapMat * kronMat C D).mulVec (bellVec 3) =
      star (w (0, 0)) * w (0, 0) + star (w (0, 1)) * w (1, 0) +
      star (w (1, 0)) * w (0, 1) + star (w (1, 1)) * w (1, 1) := by
    have h1 : star (bellVec 3) ⬝ᵥ
        (kronMat C D * swapMat * kronMat C D).mulVec (bellVec 3) =
        star w ⬝ᵥ swapMat.mulVec w := by
      calc star (bellVec 3) ⬝ᵥ (kronMat C D * swapMat * kronMat C D).mulVec (bellVec 3)
          = (star (bellVec 3) ᵥ* (kronMat C D)ᴴ) ⬝ᵥ swapMat.mulVec w := by
              rw [hCD_h]; simp only [w, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ swapMat.mulVec w := by rw [← Matrix.star_mulVec]
    rw [h1]
    simp [dotProduct, Matrix.mulVec, swapMat, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hw_eq : ∀ i j : Fin 2, w (i, j) = ((Real.sqrt 2 : ℂ)⁻¹) * (C i 0 * D j 0 + C i 1 * D j 1) := by
    intro i j
    simp [w, Matrix.mulVec, dotProduct, kronMat, bellVec, bellMat, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring
  have hquad_re : (star (bellVec 3) ⬝ᵥ
      (kronMat C D * swapMat * kronMat C D).mulVec (bellVec 3)).re =
      1 + 2 * ((c0 * d0 + c1 * d1 + c3 * d3) ^ 2 -
        (c0 ^ 2 - c1 ^ 2 - c3 ^ 2) * (d0 ^ 2 - d1 ^ 2 - d3 ^ 2)) := by
    have hval : star (bellVec 3) ⬝ᵥ
        (kronMat C D * swapMat * kronMat C D).mulVec (bellVec 3) =
        (((1 + 2 * ((c0 * d0 + c1 * d1 + c3 * d3) ^ 2 -
          (c0 ^ 2 - c1 ^ 2 - c3 ^ 2) * (d0 ^ 2 - d1 ^ 2 - d3 ^ 2))) : ℝ) : ℂ) := by
      rw [hquad_w, hw_eq 0 0, hw_eq 0 1, hw_eq 1 0, hw_eq 1 1,
        hC00_eq, hC11_eq, hC01_eq, hC10_eq, hD00_eq, hD11_eq, hD01_eq, hD10_eq]
      simp only [star_add, star_sub, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hC_hypC : (c0 : ℂ) ^ 2 - (c1 : ℂ) ^ 2 - (c2 : ℂ) ^ 2 - (c3 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hC_hyp
      have hD_hypC : (d0 : ℂ) ^ 2 - (d1 : ℂ) ^ 2 - (d2 : ℂ) ^ 2 - (d3 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hD_hyp
      have hc2_sq : (c2 : ℂ) ^ 2 = (c0 : ℂ) ^ 2 - (c1 : ℂ) ^ 2 - (c3 : ℂ) ^ 2 - 1 := by
        linear_combination -hC_hypC
      have hd2_sq : (d2 : ℂ) ^ 2 = (d0 : ℂ) ^ 2 - (d1 : ℂ) ^ 2 - (d3 : ℂ) ^ 2 - 1 := by
        linear_combination -hD_hypC
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
      ring_nf
      rw [h2]
      simp only [Complex.I_sq, hI4]
      ring_nf
      rw [hc2_sq, hd2_sq]
      ring
    rw [hval, Complex.ofReal_re]
  rw [hquad_re]
  clear_value c0 c1 c2 c3 d0 d1 d2 d3
  -- Reverse Cauchy-Schwarz (Aczél's inequality)
  set u : ℝ := Real.sqrt (c1 ^ 2 + c3 ^ 2)
  set v : ℝ := Real.sqrt (d1 ^ 2 + d3 ^ 2)
  have hu_sq : u ^ 2 = c1 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = d1 ^ 2 + d3 ^ 2 := Real.sq_sqrt (by positivity)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hcs : -(u * v) ≤ c1 * d1 + c3 * d3 := by
    have h1 : (c1 * d1 + c3 * d3) ^ 2 ≤ (u * v) ^ 2 := by
      rw [mul_pow, hu_sq, hv_sq]
      nlinarith only [sq_nonneg (c1 * d3 - c3 * d1)]
    nlinarith only [h1, mul_nonneg hu_nn hv_nn]
  have hdiff_nn : 0 ≤ c0 * d0 - u * v := by
    have hcu : u ^ 2 < c0 ^ 2 := by nlinarith only [hu_sq, hC_hyp, sq_nonneg c2]
    have hdv : v ^ 2 < d0 ^ 2 := by nlinarith only [hv_sq, hD_hyp, sq_nonneg d2]
    have hcu' : u < c0 := by nlinarith only [hcu, hc0_pos, hu_nn]
    have hdv' : v < d0 := by nlinarith only [hdv, hd0_pos, hv_nn]
    nlinarith only [hcu', hdv', hc0_pos, hd0_pos, hu_nn, hv_nn]
  have haczel : (c0 ^ 2 - c1 ^ 2 - c3 ^ 2) * (d0 ^ 2 - d1 ^ 2 - d3 ^ 2) ≤
      (c0 * d0 + c1 * d1 + c3 * d3) ^ 2 := by
    have h1 : (c0 * d0 - u * v) ^ 2 ≤ (c0 * d0 + c1 * d1 + c3 * d3) ^ 2 := by
      nlinarith only [hcs, hdiff_nn]
    have h2 : (c0 ^ 2 - u ^ 2) * (d0 ^ 2 - v ^ 2) ≤ (c0 * d0 - u * v) ^ 2 := by
      nlinarith only [sq_nonneg (c0 * v - d0 * u)]
    nlinarith only [h1, h2, hu_sq, hv_sq]
  linarith

/-- For $K \in SL_2(\mathbb{C})$ Hermitian positive definite and $s > 0$,
$K \otimes \operatorname{diag}(s, s^{-1}) + V \succeq 0$ via an explicit 3-term sum of squares. -/
private lemma kron_diag_add_swap_posSemidef
    (K : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ)
    (hKh : K.IsHermitian) (hK00 : 0 < (K 0 0).re) (hKdet : K.det = 1) (hs : 0 < s) :
    (kronMat K (Matrix.diagonal ![(s : ℂ), ((s⁻¹ : ℝ) : ℂ)]) + swapMat).PosSemidef := by
  have hK00_im : (K 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hKh.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hK11_im : (K 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hKh.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hK10 : K 1 0 = star (K 0 1) := by
    have h := congrFun (congrFun hKh.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  set a : ℝ := (K 0 0).re
  set d : ℝ := (K 1 1).re
  set b : ℂ := K 0 1
  have hK00_eq : K 0 0 = (a : ℂ) := by apply Complex.ext <;> simp [a, hK00_im]
  have hK11_eq : K 1 1 = (d : ℂ) := by apply Complex.ext <;> simp [d, hK11_im]
  have hdet_eq : (a : ℂ) * (d : ℂ) - b * star b = 1 := by
    rw [Matrix.det_fin_two, hK00_eq, hK11_eq, hK10] at hKdet
    exact hKdet
  have hM_herm : (kronMat K (Matrix.diagonal ![(s : ℂ), ((s⁻¹ : ℝ) : ℂ)]) + swapMat).IsHermitian := by
    apply Matrix.IsHermitian.add _ swapMat_isHermitian
    rw [Matrix.IsHermitian, kronMat_conjTranspose, hKh.eq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Matrix.diagonal]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun v => ?_⟩
  set v0 := v (0, 0)
  set v1 := v (0, 1)
  set v2 := v (1, 0)
  set v3 := v (1, 1)
  have ha_pos : 0 < a := hK00
  have has1_pos : 0 < a * s + 1 := by positivity
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have has1C : (a : ℂ) * (s : ℂ) + 1 ≠ 0 := by exact_mod_cast has1_pos.ne'
  set z1 : ℂ := v0 + (b * (s : ℂ) / ((a : ℂ) * (s : ℂ) + 1)) * v2
  set z2 : ℂ := v1 + ((s : ℂ) / (a : ℂ)) * v2 + (b / (a : ℂ)) * v3
  set z3 : ℂ := (star b * (s : ℂ) / ((a : ℂ) * (s : ℂ) + 1)) * v2 - v3
  have hquad : star v ⬝ᵥ
      (kronMat K (Matrix.diagonal ![(s : ℂ), ((s⁻¹ : ℝ) : ℂ)]) + swapMat).mulVec v =
      ((a * s + 1 : ℝ) : ℂ) * (star z1 * z1) +
      ((a / s : ℝ) : ℂ) * (star z2 * z2) +
      (((a * s + 1) / (a * s) : ℝ) : ℂ) * (star z3 * z3) := by
    have hdet' : (a : ℂ) * (d : ℂ) - b * (starRingEnd ℂ) b = 1 := by
      simpa [Complex.star_def] using hdet_eq
    simp [dotProduct, Matrix.mulVec, kronMat, swapMat, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.diagonal_apply, hK00_eq, hK11_eq, hK10, b, v0, v1, v2, v3, z1, z2, z3]
    field_simp [haC, hsC, has1C]
    linear_combination
      ((starRingEnd ℂ) (v (1, 0)) * v (1, 0) * (s : ℂ) ^ 2 * ((a : ℂ) * (s : ℂ) + 1) +
        (starRingEnd ℂ) (v (1, 1)) * v (1, 1) * ((a : ℂ) * (s : ℂ) + 1)) * hdet'
  rw [hquad]
  have hstar_nn : ∀ z : ℂ, 0 ≤ star z * z := by
    intro z
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im], by ring⟩
  have hc1 : (0 : ℂ) ≤ ((a * s + 1 : ℝ) : ℂ) := by exact_mod_cast has1_pos.le
  have hc2 : (0 : ℂ) ≤ ((a / s : ℝ) : ℂ) := by exact_mod_cast (div_pos ha_pos hs).le
  have hc3 : (0 : ℂ) ≤ (((a * s + 1) / (a * s) : ℝ) : ℂ) := by
    exact_mod_cast (div_pos has1_pos (mul_pos ha_pos hs)).le
  exact add_nonneg (add_nonneg (mul_nonneg hc1 (hstar_nn z1)) (mul_nonneg hc2 (hstar_nn z2)))
    (mul_nonneg hc3 (hstar_nn z3))

/-- For any positive definite Hermitian $K_1, K_2 \in SL_2(\mathbb{C})$,
$K_1 \otimes K_2 + V \succeq 0$. -/
private lemma kron_pd_add_swap_posSemidef
    (K₁ K₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (hK₁h : K₁.IsHermitian) (hK₂h : K₂.IsHermitian)
    (hK₁_pd : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ K₁.mulVec v).re)
    (hK₂_pd : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ K₂.mulVec v).re)
    (hK₁det : K₁.det = 1) (hK₂det : K₂.det = 1) :
    (kronMat K₁ K₂ + swapMat).PosSemidef := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := (hK₂h.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK₂h.eigenvectorUnitary
  have hU_unit' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK₂h.eigenvectorUnitary
  have hK₂_diag : Uᴴ * K₂ * U = Matrix.diagonal (fun i => (hK₂h.eigenvalues i : ℂ)) := by
    have hspec := hK₂h.spectral_theorem
    calc Uᴴ * K₂ * U
        = Uᴴ * (U * (Matrix.diagonal (fun i => (hK₂h.eigenvalues i : ℂ)) * Uᴴ)) * U := by
            conv_lhs => rw [hspec]
            simp only [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
              Matrix.star_eq_conjTranspose, RCLike.ofReal_eq_complex_ofReal]
            rfl
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hK₂h.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hK₂h.eigenvalues i : ℂ)) := by
            rw [hU_unit, Matrix.one_mul, Matrix.mul_one]
  -- Eigenvalues of K₂ are positive and multiply to 1
  have heig_pos : ∀ i : Fin 2, 0 < hK₂h.eigenvalues i := by
    intro i
    let e : Fin 2 → ℂ := Pi.single i 1
    have he_ne : U.mulVec e ≠ 0 := by
      intro h0
      have := congrArg (Uᴴ.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have := congrFun this i
      simp [e] at this
    have hpos := hK₂_pd (U.mulVec e) he_ne
    have hq : star (U.mulVec e) ⬝ᵥ K₂.mulVec (U.mulVec e) = (hK₂h.eigenvalues i : ℂ) := by
      calc star (U.mulVec e) ⬝ᵥ K₂.mulVec (U.mulVec e)
          = star e ⬝ᵥ (Uᴴ * K₂ * U).mulVec e := by
              simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        _ = (hK₂h.eigenvalues i : ℂ) := by
              rw [hK₂_diag]
              fin_cases i <;> simp [e, dotProduct, Matrix.mulVec_diagonal]
    rw [hq, Complex.ofReal_re] at hpos
    exact hpos
  have heig_prod : hK₂h.eigenvalues 0 * hK₂h.eigenvalues 1 = 1 := by
    have hdet : (Uᴴ * K₂ * U).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det), mul_assoc,
        ← Matrix.det_mul, hU_unit, Matrix.det_one, mul_one, hK₂det]
    rw [hK₂_diag, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    exact_mod_cast hdet
  set s : ℝ := hK₂h.eigenvalues 0
  have hs : 0 < s := heig_pos 0
  have heig1 : hK₂h.eigenvalues 1 = s⁻¹ := by
    have h : s * hK₂h.eigenvalues 1 = 1 := heig_prod
    exact eq_inv_of_mul_eq_one_right h
  have hdiag_eq : Matrix.diagonal (fun i => (hK₂h.eigenvalues i : ℂ)) =
      Matrix.diagonal ![(s : ℂ), ((s⁻¹ : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, s, heig1]
  -- K := Uᴴ * K₁ * U is Hermitian positive definite with det 1
  let K : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * K₁ * U
  have hKh : K.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK₁h.eq,
      Matrix.mul_assoc]
  have hK00 : 0 < (K 0 0).re := by
    let e0 : Fin 2 → ℂ := Pi.single 0 1
    have he_ne : U.mulVec e0 ≠ 0 := by
      intro h0
      have := congrArg (Uᴴ.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have := congrFun this 0
      simp [e0] at this
    have hpos := hK₁_pd (U.mulVec e0) he_ne
    have hq : star (U.mulVec e0) ⬝ᵥ K₁.mulVec (U.mulVec e0) = K 0 0 := by
      calc star (U.mulVec e0) ⬝ᵥ K₁.mulVec (U.mulVec e0)
          = star e0 ⬝ᵥ K.mulVec e0 := by
              simp only [K, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        _ = K 0 0 := by simp [e0, dotProduct, Matrix.mulVec]
    rwa [hq] at hpos
  have hKdet : K.det = 1 := by
    simp only [K]
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det), mul_assoc,
      ← Matrix.det_mul, hU_unit, Matrix.det_one, mul_one, hK₁det]
  have hbase : (kronMat K (Matrix.diagonal ![(s : ℂ), ((s⁻¹ : ℝ) : ℂ)]) + swapMat).PosSemidef :=
    kron_diag_add_swap_posSemidef K s hKh hK00 hKdet hs
  have hconj : kronMat U U *
      (kronMat K (Matrix.diagonal ![(s : ℂ), ((s⁻¹ : ℝ) : ℂ)]) + swapMat) *
      (kronMat U U)ᴴ = kronMat K₁ K₂ + swapMat := by
    rw [← hdiag_eq, ← hK₂_diag]
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    · simp only [K, kronMat_conjTranspose, kronMat_mul, Matrix.mul_assoc]
      have h1 : U * (Uᴴ * K₁ * U) * Uᴴ = K₁ := by
        calc U * (Uᴴ * K₁ * U) * Uᴴ
            = (U * Uᴴ) * K₁ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = K₁ := by rw [hU_unit', Matrix.one_mul, Matrix.mul_one]
      have h2 : U * (Uᴴ * K₂ * U) * Uᴴ = K₂ := by
        calc U * (Uᴴ * K₂ * U) * Uᴴ
            = (U * Uᴴ) * K₂ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = K₂ := by rw [hU_unit', Matrix.one_mul, Matrix.mul_one]
      rw [show U * (Uᴴ * (K₁ * (U * Uᴴ))) = U * (Uᴴ * K₁ * U) * Uᴴ by simp only [Matrix.mul_assoc],
        show U * (Uᴴ * (K₂ * (U * Uᴴ))) = U * (Uᴴ * K₂ * U) * Uᴴ by simp only [Matrix.mul_assoc],
        h1, h2]
    · have hswap_inv := swapMat_unitary_conj Uᴴ (by simpa using hU_unit')
      simpa [kronMat_conjTranspose] using hswap_inv
  rw [← hconj]
  exact hbase.mul_mul_conjTranspose_same (kronMat U U)

/-- Core rank-3 binegativity theorem: if $P$ is rank-3 PSD annihilating an entangled unit vector
$\psi$, and $P^{T_2} - \lambda (|\psi\rangle\langle\psi|)^{T_2} \succeq 0$ with $\lambda > 0$,
then $P^{T_2} + \lambda (|\psi\rangle\langle\psi|)^{T_2} \succeq 0$. -/
private lemma rank3_binegativity
    (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ψ : Fin 2 × Fin 2 → ℂ) (lam : ℝ)
    (hP : P.PosSemidef) (hPψ : P.mulVec ψ = 0)
    (hPpos : ∀ v : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ v = 0 → v ≠ 0 → 0 < (star v ⬝ᵥ P.mulVec v).re)
    (hψ_norm : ∑ p, ‖ψ p‖ ^ 2 = 1) (hψ_ent : (toMat2 ψ).det ≠ 0) (hlam : 0 < lam)
    (hσ : (partialTranspose P -
      (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef) :
    (partialTranspose P +
      (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef := by
  have hψ_ent' : ψ (0, 0) * ψ (1, 1) ≠ ψ (0, 1) * ψ (1, 0) := by
    rw [Matrix.det_fin_two] at hψ_ent
    exact sub_ne_zero.mp hψ_ent
  obtain ⟨A, B, N, p, c₀, hA_det, hB_det, hN_pos, hp_pos, hp_sum, hp01, hp21, hc₀_ne,
    hP_nf, hψ_nf⟩ := normal_form_rank3 P ψ hP hPψ hPpos hψ_norm hψ_ent'
  let P₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ i : Fin 3, (p i : ℂ) •
      Matrix.vecMulVec (bellVec i.castSucc) (star (bellVec i.castSucc))
  let Bc : Matrix (Fin 2) (Fin 2) ℂ := B.map (starRingEnd ℂ)
  have hBc_det : Bc.det = 1 := by
    rw [Matrix.det_fin_two]; simp only [Bc, Matrix.map_apply]
    rw [← map_mul, ← map_mul, ← map_sub]
    have h := hB_det; rw [Matrix.det_fin_two] at h; rw [h, map_one]
  -- Partial transpose of P
  have hPT_P : partialTranspose P =
      (N : ℂ) • (kronMat A Bc * partialTranspose P₀ * (kronMat A Bc)ᴴ) := by
    rw [hP_nf, partialTranspose_smul, partialTranspose_kron_conj]
  -- Partial transpose of |ψ⟩⟨ψ|
  have hψ_proj : Matrix.vecMulVec ψ (star ψ) =
      ((‖c₀‖ ^ 2 : ℝ) : ℂ) •
        (kronMat Aᴴ.adjugate Bᴴ.adjugate *
          Matrix.vecMulVec (bellVec 3) (star (bellVec 3)) *
          (kronMat Aᴴ.adjugate Bᴴ.adjugate)ᴴ) := by
    rw [hψ_nf]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.star_apply,
      star_smul, smul_eq_mul]
    have hc_norm : c₀ * star c₀ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc c₀ * (∑ x, kronMat Aᴴ.adjugate Bᴴ.adjugate i x * bellVec 3 x) *
          (star c₀ * star (∑ x, kronMat Aᴴ.adjugate Bᴴ.adjugate j x * bellVec 3 x))
        = (c₀ * star c₀) *
            ((∑ x, kronMat Aᴴ.adjugate Bᴴ.adjugate i x * bellVec 3 x) *
              ∑ y, star (bellVec 3 y) * star (kronMat Aᴴ.adjugate Bᴴ.adjugate j y)) := by
            simp only [star_sum, star_mul']
            have hsw : ∑ x, star (kronMat Aᴴ.adjugate Bᴴ.adjugate j x) * star (bellVec 3 x) =
                ∑ y, star (bellVec 3 y) * star (kronMat Aᴴ.adjugate Bᴴ.adjugate j y) :=
              Finset.sum_congr rfl fun y _ => mul_comm _ _
            rw [hsw]; ring
      _ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) *
            ∑ y, (∑ x, kronMat Aᴴ.adjugate Bᴴ.adjugate i x *
              (bellVec 3 x * star (bellVec 3 y))) *
              star (kronMat Aᴴ.adjugate Bᴴ.adjugate j y) := by
            rw [hc_norm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
  have hB_adj_map : Bᴴ.adjugate.map (starRingEnd ℂ) = Bc.adjugateᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bc, Matrix.adjugate_fin_two, Matrix.conjTranspose_apply, Matrix.map_apply]
  have hA_adj_h : Aᴴ.adjugate = A.adjugateᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply]
  have hPT_ψ : partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
      ((‖c₀‖ ^ 2 / 2 : ℝ) : ℂ) •
        (kronMat A.adjugateᴴ Bc.adjugateᴴ * swapMat * (kronMat A.adjugateᴴ Bc.adjugateᴴ)ᴴ) := by
    rw [hψ_proj, partialTranspose_smul, partialTranspose_kron_conj, partialTranspose_bellProj3,
      hB_adj_map, hA_adj_h, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    push_cast; ring
  -- Define C = A.adjugate * A.adjugateᴴ and D = Bc.adjugate * Bc.adjugateᴴ
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := kronMat A.adjugate Bc.adjugate
  let C : Matrix (Fin 2) (Fin 2) ℂ := A.adjugate * A.adjugateᴴ
  let D : Matrix (Fin 2) (Fin 2) ℂ := Bc.adjugate * Bc.adjugateᴴ
  have hMA : M * kronMat A Bc = 1 := by
    simp only [M, kronMat_mul, Matrix.adjugate_mul, hA_det, hBc_det, one_smul, kronMat_one]
  have hAM : kronMat A Bc * M = 1 := by
    simp only [M, kronMat_mul, Matrix.mul_adjugate, hA_det, hBc_det, one_smul, kronMat_one]
  have hMAh : (kronMat A Bc)ᴴ * Mᴴ = 1 := by
    have := congrArg Matrix.conjTranspose hMA
    simpa [Matrix.conjTranspose_mul] using this
  have hM_psi : M * kronMat A.adjugateᴴ Bc.adjugateᴴ = kronMat C D := by
    simp only [M, C, D, kronMat_mul]
  have hCh : C.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [C, Matrix.conjTranspose_mul]
  have hDh : D.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [D, Matrix.conjTranspose_mul]
  have hCdet : C.det = 1 := by
    simp only [C, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_adjugate, hA_det,
      one_pow, star_one, mul_one]
  have hDdet : D.det = 1 := by
    simp only [D, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_adjugate, hBc_det,
      one_pow, star_one, mul_one]
  have hC_pd : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ C.mulVec v).re := by
    intro v hv
    have hw_ne : A.adjugateᴴ.mulVec v ≠ 0 := by
      intro h0
      have h1 : Aᴴ * A.adjugateᴴ = 1 := by
        have := congrArg Matrix.conjTranspose (Matrix.adjugate_mul A)
        simpa [Matrix.conjTranspose_mul, hA_det] using this
      have := congrArg (Aᴴ.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv this
    have hq : (star v ⬝ᵥ C.mulVec v).re = ∑ i : Fin 2, ‖(A.adjugateᴴ.mulVec v) i‖ ^ 2 := by
      have h1 : star v ⬝ᵥ C.mulVec v =
          star (A.adjugateᴴ.mulVec v) ⬝ᵥ (A.adjugateᴴ.mulVec v) := by
        calc star v ⬝ᵥ C.mulVec v
            = (star v ᵥ* A.adjugate) ⬝ᵥ A.adjugateᴴ.mulVec v := by
                simp only [C, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = star (A.adjugateᴴ.mulVec v) ⬝ᵥ A.adjugateᴴ.mulVec v := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hq]
    obtain ⟨i, hi⟩ : ∃ i, (A.adjugateᴴ.mulVec v) i ≠ 0 := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hD_pd : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ D.mulVec v).re := by
    intro v hv
    have hw_ne : Bc.adjugateᴴ.mulVec v ≠ 0 := by
      intro h0
      have h1 : Bcᴴ * Bc.adjugateᴴ = 1 := by
        have := congrArg Matrix.conjTranspose (Matrix.adjugate_mul Bc)
        simpa [Matrix.conjTranspose_mul, hBc_det] using this
      have := congrArg (Bcᴴ.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv this
    have hq : (star v ⬝ᵥ D.mulVec v).re = ∑ i : Fin 2, ‖(Bc.adjugateᴴ.mulVec v) i‖ ^ 2 := by
      have h1 : star v ⬝ᵥ D.mulVec v =
          star (Bc.adjugateᴴ.mulVec v) ⬝ᵥ (Bc.adjugateᴴ.mulVec v) := by
        calc star v ⬝ᵥ D.mulVec v
            = (star v ᵥ* Bc.adjugate) ⬝ᵥ Bc.adjugateᴴ.mulVec v := by
                simp only [D, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = star (Bc.adjugateᴴ.mulVec v) ⬝ᵥ Bc.adjugateᴴ.mulVec v := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hq]
    obtain ⟨i, hi⟩ : ∃ i, (Bc.adjugateᴴ.mulVec v) i ≠ 0 := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hC00 : 0 < (C 0 0).re := by
    have h := hC_pd (Pi.single 0 1) (by intro h0; have := congrFun h0 0; simp at this)
    simpa [dotProduct, Matrix.mulVec] using h
  have hD00 : 0 < (D 0 0).re := by
    have h := hD_pd (Pi.single 0 1) (by intro h0; have := congrFun h0 0; simp at this)
    simpa [dotProduct, Matrix.mulVec] using h
  have hCD_h : (kronMat C D)ᴴ = kronMat C D := by
    rw [kronMat_conjTranspose, hCh.eq, hDh.eq]
  -- Conjugate σ by M and divide by N
  set t : ℝ := lam * ‖c₀‖ ^ 2 / (2 * N)
  have ht_pos : 0 < t := by
    have hc_pos : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₀_ne)
    positivity
  have hconj_P : M * partialTranspose P * Mᴴ = (N : ℂ) • partialTranspose P₀ := by
    rw [hPT_P, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc M * (kronMat A Bc * partialTranspose P₀ * (kronMat A Bc)ᴴ) * Mᴴ
        = (M * kronMat A Bc) * partialTranspose P₀ * ((kronMat A Bc)ᴴ * Mᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = partialTranspose P₀ := by rw [hMA, hMAh, Matrix.one_mul, Matrix.mul_one]
  have hconj_ψ : M * partialTranspose (Matrix.vecMulVec ψ (star ψ)) * Mᴴ =
      ((‖c₀‖ ^ 2 / 2 : ℝ) : ℂ) • (kronMat C D * swapMat * kronMat C D) := by
    rw [hPT_ψ, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hMh : (kronMat A.adjugateᴴ Bc.adjugateᴴ)ᴴ * Mᴴ = kronMat C D := by
      have := congrArg Matrix.conjTranspose hM_psi
      simpa [Matrix.conjTranspose_mul, hCD_h] using this
    calc M * (kronMat A.adjugateᴴ Bc.adjugateᴴ * swapMat *
            (kronMat A.adjugateᴴ Bc.adjugateᴴ)ᴴ) * Mᴴ
        = (M * kronMat A.adjugateᴴ Bc.adjugateᴴ) * swapMat *
            ((kronMat A.adjugateᴴ Bc.adjugateᴴ)ᴴ * Mᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = kronMat C D * swapMat * kronMat C D := by rw [hM_psi, hMh]
  have hσ_red : (partialTranspose P₀ -
      (t : ℂ) • (kronMat C D * swapMat * kronMat C D)).PosSemidef := by
    have h1 : (M * (partialTranspose P -
        (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) * Mᴴ).PosSemidef :=
      hσ.mul_mul_conjTranspose_same M
    have h2 : M * (partialTranspose P -
        (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) * Mᴴ =
        (N : ℂ) • (partialTranspose P₀ -
          (t : ℂ) • (kronMat C D * swapMat * kronMat C D)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hconj_P, hconj_ψ, smul_sub, smul_smul, smul_smul]
      congr 2
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      simp only [t]; push_cast; field_simp [hNC]
    rw [h2] at h1
    have hinv : ((N⁻¹ : ℝ) : ℂ) • ((N : ℂ) • (partialTranspose P₀ -
        (t : ℂ) • (kronMat C D * swapMat * kronMat C D))) =
        partialTranspose P₀ - (t : ℂ) • (kronMat C D * swapMat * kronMat C D) := by
      rw [smul_smul]
      have : ((N⁻¹ : ℝ) : ℂ) * (N : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hN_pos.ne'
      rw [this, one_smul]
    rw [← hinv]
    exact h1.smul (by exact_mod_cast (inv_pos.mpr hN_pos).le)
  -- Step A: Test hσ_red on bellVec 3 to deduce t ≤ 1/2 - p 1
  have ht_le : t ≤ 1 / 2 - p 1 := by
    have hq_nn : 0 ≤ (star (bellVec 3) ⬝ᵥ
        (partialTranspose P₀ - (t : ℂ) • (kronMat C D * swapMat * kronMat C D)).mulVec
          (bellVec 3)).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ_red).2 (bellVec 3)
      exact (Complex.le_def.mp h).1
    have hP0_e3 : star (bellVec 3) ⬝ᵥ (partialTranspose P₀).mulVec (bellVec 3) =
        ((1 / 2 - p 1 : ℝ) : ℂ) := by
      rw [partialTranspose_bell_diag p hp_sum]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        dotProduct_add, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        smul_eq_mul, bellVec_orthonormal]
      norm_num
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hP0_e3, smul_eq_mul, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq_nn
    have hswap_ge := swap_bell3_quad_ge_one C D hCh hDh hC00 hD00 hCdet hDdet
    nlinarith
  -- Step B: partialTranspose P₀ - t • 1 ⪰ 0
  have hP0_sub_t : (partialTranspose P₀ - (t : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef := by
    have hdecomp : partialTranspose P₀ - (t : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        ((1 / 2 - p 2 - t : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 0) (star (bellVec 0)) +
        ((1 / 2 - t : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 1) (star (bellVec 1)) +
        ((1 / 2 - p 0 - t : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 2) (star (bellVec 2)) +
        ((1 / 2 - p 1 - t : ℝ) : ℂ) • Matrix.vecMulVec (bellVec 3) (star (bellVec 3)) := by
      rw [partialTranspose_bell_diag p hp_sum, ← bellVec_completeness,
        Fin.sum_univ_four, smul_add, smul_add, smul_add]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hdecomp]
    have hproj_psd : ∀ k : Fin 4, (Matrix.vecMulVec (bellVec k) (star (bellVec k))).PosSemidef := by
      intro k
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun v => ?_⟩
      have h1 : star v ⬝ᵥ (Matrix.vecMulVec (bellVec k) (star (bellVec k))).mulVec v =
          star (star (bellVec k) ⬝ᵥ v) * (star (bellVec k) ⬝ᵥ v) := by
        rw [Matrix.vecMulVec_mulVec]
        simp only [dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        congr 1
        simp [dotProduct, mul_comm]
      rw [h1, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      exact ⟨by nlinarith [mul_self_nonneg (star (bellVec k) ⬝ᵥ v).re,
          mul_self_nonneg (star (bellVec k) ⬝ᵥ v).im], by ring⟩
    refine ((((hproj_psd 0).smul ?_).add ((hproj_psd 1).smul ?_)).add
      ((hproj_psd 2).smul ?_)).add ((hproj_psd 3).smul ?_)
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 / 2 - p 2 - t)
    · exact_mod_cast (by linarith [hp_pos 1] : (0 : ℝ) ≤ 1 / 2 - t)
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 / 2 - p 0 - t)
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 / 2 - p 1 - t)
  -- Step C: 1 + (C ⊗ D) V (C ⊗ D) ⪰ 0
  have hone_add_swap : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      kronMat C D * swapMat * kronMat C D).PosSemidef := by
    let K₁ : Matrix (Fin 2) (Fin 2) ℂ := C.adjugate * C.adjugate
    let K₂ : Matrix (Fin 2) (Fin 2) ℂ := D.adjugate * D.adjugate
    have hCadj_h : C.adjugateᴴ = C.adjugate := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] <;>
        exact congrFun (congrFun hCh.eq _) _
    have hDadj_h : D.adjugateᴴ = D.adjugate := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] <;>
        exact congrFun (congrFun hDh.eq _) _
    have hK₁h : K₁.IsHermitian := by
      rw [Matrix.IsHermitian]; simp [K₁, Matrix.conjTranspose_mul, hCadj_h]
    have hK₂h : K₂.IsHermitian := by
      rw [Matrix.IsHermitian]; simp [K₂, Matrix.conjTranspose_mul, hDadj_h]
    have hK₁det : K₁.det = 1 := by
      simp [K₁, Matrix.det_mul, Matrix.det_adjugate, hCdet]
    have hK₂det : K₂.det = 1 := by
      simp [K₂, Matrix.det_mul, Matrix.det_adjugate, hDdet]
    have hK₁_pd : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ K₁.mulVec v).re := by
      intro v hv
      have hw_ne : C.adjugate.mulVec v ≠ 0 := by
        intro h0
        have := congrArg (C.mulVec ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hCdet, one_smul,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hv this
      have hq : (star v ⬝ᵥ K₁.mulVec v).re = ∑ i : Fin 2, ‖(C.adjugate.mulVec v) i‖ ^ 2 := by
        have h1 : star v ⬝ᵥ K₁.mulVec v =
            star (C.adjugate.mulVec v) ⬝ᵥ C.adjugate.mulVec v := by
          dsimp only [K₁]
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          conv_lhs => rw [← hCadj_h, ← Matrix.star_mulVec, hCadj_h]
        rw [h1, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hq]
      obtain ⟨i, hi⟩ : ∃ i, (C.adjugate.mulVec v) i ≠ 0 := Function.ne_iff.mp hw_ne
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hK₂_pd : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ K₂.mulVec v).re := by
      intro v hv
      have hw_ne : D.adjugate.mulVec v ≠ 0 := by
        intro h0
        have := congrArg (D.mulVec ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hDdet, one_smul,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hv this
      have hq : (star v ⬝ᵥ K₂.mulVec v).re = ∑ i : Fin 2, ‖(D.adjugate.mulVec v) i‖ ^ 2 := by
        have h1 : star v ⬝ᵥ K₂.mulVec v =
            star (D.adjugate.mulVec v) ⬝ᵥ D.adjugate.mulVec v := by
          dsimp only [K₂]
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          conv_lhs => rw [← hDadj_h, ← Matrix.star_mulVec, hDadj_h]
        rw [h1, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hq]
      obtain ⟨i, hi⟩ : ∃ i, (D.adjugate.mulVec v) i ≠ 0 := Function.ne_iff.mp hw_ne
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hbase := kron_pd_add_swap_posSemidef K₁ K₂ hK₁h hK₂h hK₁_pd hK₂_pd hK₁det hK₂det
    have hconj : kronMat C D * (kronMat K₁ K₂ + swapMat) * (kronMat C D)ᴴ =
        1 + kronMat C D * swapMat * kronMat C D := by
      rw [hCD_h, Matrix.mul_add, Matrix.add_mul]
      congr 1
      simp only [K₁, K₂, kronMat_mul]
      have hC1 : C * (C.adjugate * C.adjugate) * C = 1 := by
        calc C * (C.adjugate * C.adjugate) * C
            = (C * C.adjugate) * (C.adjugate * C) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hCdet, one_smul, Matrix.one_mul]
      have hD1 : D * (D.adjugate * D.adjugate) * D = 1 := by
        calc D * (D.adjugate * D.adjugate) * D
            = (D * D.adjugate) * (D.adjugate * D) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hDdet, one_smul, Matrix.one_mul]
      rw [hC1, hD1, kronMat_one]
    rw [← hconj]
    exact hbase.mul_mul_conjTranspose_same (kronMat C D)
  -- Step D: Combine and conjugate back by A ⊗ Bc
  have hsum_psd : (partialTranspose P₀ +
      (t : ℂ) • (kronMat C D * swapMat * kronMat C D)).PosSemidef := by
    have h := hP0_sub_t.add (hone_add_swap.smul (show (0 : ℂ) ≤ (t : ℂ) by exact_mod_cast ht_pos.le))
    have heq : (partialTranspose P₀ - (t : ℂ) • 1) +
        (t : ℂ) • (1 + kronMat C D * swapMat * kronMat C D) =
        partialTranspose P₀ + (t : ℂ) • (kronMat C D * swapMat * kronMat C D) := by
      rw [smul_add]; abel
    rwa [heq] at h
  have hfinal_eq : partialTranspose P +
      (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
      (N : ℂ) • (kronMat A Bc *
        (partialTranspose P₀ + (t : ℂ) • (kronMat C D * swapMat * kronMat C D)) *
        (kronMat A Bc)ᴴ) := by
    have h2 : M * (partialTranspose P +
        (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) * Mᴴ =
        (N : ℂ) • (partialTranspose P₀ +
          (t : ℂ) • (kronMat C D * swapMat * kronMat C D)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hconj_P, hconj_ψ, smul_add, smul_smul, smul_smul]
      congr 2
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      simp only [t]; push_cast; field_simp [hNC]
    have hMh_AM : Mᴴ * (kronMat A Bc)ᴴ = 1 := by
      have := congrArg Matrix.conjTranspose hAM
      simpa [Matrix.conjTranspose_mul] using this
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h2]
    calc partialTranspose P + (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))
        = 1 * (partialTranspose P + (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) * 1 := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = (kronMat A Bc * M) *
            (partialTranspose P + (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) *
            (Mᴴ * (kronMat A Bc)ᴴ) := by rw [hAM, hMh_AM]
      _ = kronMat A Bc *
            (M * (partialTranspose P + (lam : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))) * Mᴴ) *
            (kronMat A Bc)ᴴ := by simp only [Matrix.mul_assoc]
  rw [hfinal_eq]
  exact (hsum_psd.mul_mul_conjTranspose_same (kronMat A Bc)).smul (by exact_mod_cast hN_pos.le)

theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  intro σ hσ
  exact reduction_to_rank3 rank3_binegativity σ hσ.1

end OpenQuantumProblem18
