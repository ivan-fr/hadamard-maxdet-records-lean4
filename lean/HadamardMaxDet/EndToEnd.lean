import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# End-to-End Formal Proof of Orrick–Solomon Theorem 3.1 in Lean 4

Proves via a clean 2×2 block Schur complement (requiring zero Sherman–Morrison inverse algebra!)
that for any 3-normalized Hadamard matrix `N` of order `4 * k` (`k > 0`), the `(4 * k + 1) × (4 * k + 1)`
sign matrix `Γ(N)` constructed by negating the first `k` columns, flipping the upper-left `3 × k`
block from `-1` to `+1`, and bordering with `(1, -1ᵀ; 1, ·)` has exact integer determinant:

  `|(gammaMatrixInt k N).det| = 2 ^ (4 * k) * ((8 * k + excessInt N) / 4) * k ^ (2 * k - 1)`.
-/

open Matrix Finset

namespace OrrickSolomon

section OverRat

variable {k : ℕ}

/-- Excess of a square matrix: sum of all entries. -/
def excess {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j

/-- Canonical entry of the first 3 rows of a 3-normalized Hadamard matrix of order `4 * k`. -/
def canonEntry (k : ℕ) (r : Fin 3) (c : Fin (4 * k)) : ℚ :=
  match r.val with
  | 0 => if c.val < 2 * k then 1 else -1
  | 1 => if c.val < k ∨ (2 * k ≤ c.val ∧ c.val < 3 * k) then 1 else -1
  | _ => if c.val < k ∨ 3 * k ≤ c.val then 1 else -1

/-- A matrix `N` of order `4 * k` is 3-normalized if its first 3 rows match `canonEntry`. -/
def IsThreeNormalized (k : ℕ) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) : Prop :=
  ∀ (r : Fin 3) (hr : r.val < 4 * k) (c : Fin (4 * k)),
    N ⟨r.val, hr⟩ c = canonEntry k r c

/-- Column sign factor: `-1` on `[0, k)`, `+1` on `[k, 4*k)`. -/
def colSign (k : ℕ) (c : Fin (4 * k)) : ℚ :=
  if c.val < k then -1 else 1

/-- Indicator vector `e3` (1 on rows 0, 1, 2; 0 elsewhere). -/
def e3 (k : ℕ) (i : Fin (4 * k)) : ℚ :=
  if i.val < 3 then 1 else 0

/-- Indicator vector `ek` (1 on columns `[0, k)`; 0 elsewhere). -/
def ek (k : ℕ) (j : Fin (4 * k)) : ℚ :=
  if j.val < k then 1 else 0

/-- `N'`: negate the first `k` columns of `N`. -/
def matN' (k : ℕ) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) :
    Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ :=
  N * Matrix.diagonal (colSign k)

/-- `N''`: rank-1 update `N' + 2 • (e3 ⊗ ek)` flipping the top-left `3 × k` block from `-1` to `+1`. -/
def matN'' (k : ℕ) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) :
    Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ :=
  matN' k N + Matrix.of fun i j => 2 * e3 k i * ek k j

/-- The `(1 + 4k) × (1 + 4k)` Orrick–Solomon matrix `Γ(N)`. -/
def gammaMatrix (k : ℕ) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) :
    Matrix (Unit ⊕ Fin (4 * k)) (Unit ⊕ Fin (4 * k)) ℚ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ => (1 : ℚ))
    (Matrix.of fun _ _ => (-1 : ℚ))
    (Matrix.of fun _ _ => (1 : ℚ))
    (matN'' k N)

/-- Cardinality of each quarter-block of `Fin (4 * k)`. -/
lemma card_block0 (k : ℕ) : (univ.filter fun c : Fin (4 * k) => c.val < k).card = k := by
  have h : (univ.filter fun c : Fin (4 * k) => c.val < k) =
      (Finset.range k).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩) := by
    ext ⟨v, hv⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
      Subtype.exists, mem_range]
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, hw, heq⟩ => heq ▸ hw⟩
  rw [h, card_image_of_injective _ (fun a b hab => Subtype.ext (by simpa using hab)),
    card_attach, card_range]

lemma card_block1 (k : ℕ) :
    (univ.filter fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k).card = k := by
  have h : (univ.filter fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k) =
      (Finset.range k).attach.image
        (fun x => ⟨k + x.1, by have := Finset.mem_range.1 x.2; omega⟩) := by
    ext ⟨v, hv⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
      Subtype.exists, mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨v - k, by omega, by omega⟩, fun ⟨w, hw, heq⟩ => by omega⟩
  rw [h, card_image_of_injective _ (fun a b hab => by
    apply Subtype.ext; have h1 := congrArg Fin.val hab; dsimp at h1; omega),
    card_attach, card_range]

lemma card_block2 (k : ℕ) :
    (univ.filter fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k).card = k := by
  have h : (univ.filter fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k) =
      (Finset.range k).attach.image
        (fun x => ⟨2 * k + x.1, by have := Finset.mem_range.1 x.2; omega⟩) := by
    ext ⟨v, hv⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
      Subtype.exists, mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨v - 2 * k, by omega, by omega⟩, fun ⟨w, hw, heq⟩ => by omega⟩
  rw [h, card_image_of_injective _ (fun a b hab => by
    apply Subtype.ext; have h1 := congrArg Fin.val hab; dsimp at h1; omega),
    card_attach, card_range]

lemma card_block3 (k : ℕ) :
    (univ.filter fun c : Fin (4 * k) => 3 * k ≤ c.val).card = k := by
  have h : (univ.filter fun c : Fin (4 * k) => 3 * k ≤ c.val) =
      (Finset.range k).attach.image
        (fun x => ⟨3 * k + x.1, by have := Finset.mem_range.1 x.2; omega⟩) := by
    ext ⟨v, hv⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
      Subtype.exists, mem_range]
    exact ⟨fun h1 => ⟨v - 3 * k, by omega, by omega⟩, fun ⟨w, hw, heq⟩ => by omega⟩
  rw [h, card_image_of_injective _ (fun a b hab => by
    apply Subtype.ext; have h1 := congrArg Fin.val hab; dsimp at h1; omega),
    card_attach, card_range]

/-- Split any sum over `Fin (4 * k)` into the four `k`-blocks. -/
lemma sum_four_blocks (k : ℕ) (f : Fin (4 * k) → ℚ) :
    ∑ c : Fin (4 * k), f c =
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), f c) +
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k), f c) +
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k), f c) +
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val), f c) := by
  have h1 : ∑ c : Fin (4 * k), f c =
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < 2 * k), f c) +
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => ¬(c.val < 2 * k)), f c) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < 2 * k), f c =
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), f c) +
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k), f c) := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun c : Fin (4 * k) => c.val < 2 * k)
      (fun c => c.val < k)]
    congr 1 <;> refine sum_congr ?_ (fun _ _ => rfl) <;> ext c <;> simp <;> omega
  have h3 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => ¬(c.val < 2 * k)), f c =
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k), f c) +
      (∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val), f c) := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun c : Fin (4 * k) => ¬(c.val < 2 * k))
      (fun c => c.val < 3 * k)]
    congr 1 <;> refine sum_congr ?_ (fun _ _ => rfl) <;> ext c <;> simp only [mem_filter, mem_univ, true_and] <;> omega
  linarith

/-- Proposition 2.9 of Orrick–Solomon: for every row `i ≥ 3` of a 3-normalized Hadamard matrix,
    the sum over the first `k` columns equals `1/4` of the full row sum! -/
lemma prop_2_9 {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (_hk : 0 < k) (hH : N * Nᵀ = (4 * k : ℚ) • 1) (h3 : IsThreeNormalized k N)
    (i : Fin (4 * k)) (hi : 3 ≤ i.val) :
    4 * (∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c) =
      ∑ c : Fin (4 * k), N i c := by
  have orth (r : Fin 3) : ∑ c : Fin (4 * k), N i c * canonEntry k r c = 0 := by
    have hr : r.val < 4 * k := by omega
    have hne : i ≠ ⟨r.val, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hmul := congrFun (congrFun hH i) ⟨r.val, hr⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      hne, ↓reduceIte, smul_zero] at hmul
    simpa [h3 r hr] using hmul
  have o0 := orth ⟨0, by omega⟩
  have o1 := orth ⟨1, by omega⟩
  have o2 := orth ⟨2, by omega⟩
  rw [sum_four_blocks k] at o0 o1 o2
  have s0 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c * canonEntry k ⟨0, by omega⟩ c =
      ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c :=
    sum_congr rfl fun c hc => by simp [canonEntry]; simp at hc; omega
  have s01 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k),
      N i c * canonEntry k ⟨0, by omega⟩ c =
      ∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k), N i c :=
    sum_congr rfl fun c hc => by simp [canonEntry]; simp at hc; omega
  have s02 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k),
      N i c * canonEntry k ⟨0, by omega⟩ c =
      -(∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k), N i c) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun c hc => ?_
    simp [canonEntry]; simp at hc; omega
  have s03 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val),
      N i c * canonEntry k ⟨0, by omega⟩ c =
      -(∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val), N i c) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun c hc => ?_
    simp [canonEntry]; simp at hc; omega
  have s10 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c * canonEntry k ⟨1, by omega⟩ c =
      ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c :=
    sum_congr rfl fun c hc => by simp [canonEntry]; simp at hc; omega
  have s11 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k),
      N i c * canonEntry k ⟨1, by omega⟩ c =
      -(∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k), N i c) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun c hc => ?_
    simp [canonEntry]; simp at hc; omega
  have s12 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k),
      N i c * canonEntry k ⟨1, by omega⟩ c =
      ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k), N i c :=
    sum_congr rfl fun c hc => by simp [canonEntry]; simp at hc; omega
  have s13 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val),
      N i c * canonEntry k ⟨1, by omega⟩ c =
      -(∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val), N i c) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun c hc => ?_
    simp [canonEntry]; simp at hc; omega
  have s20 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c * canonEntry k ⟨2, by omega⟩ c =
      ∑ c ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i c :=
    sum_congr rfl fun c hc => by simp [canonEntry]; simp at hc; omega
  have s21 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k),
      N i c * canonEntry k ⟨2, by omega⟩ c =
      -(∑ c ∈ univ.filter (fun c : Fin (4 * k) => k ≤ c.val ∧ c.val < 2 * k), N i c) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun c hc => ?_
    simp [canonEntry]; simp at hc; omega
  have s22 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k),
      N i c * canonEntry k ⟨2, by omega⟩ c =
      -(∑ c ∈ univ.filter (fun c : Fin (4 * k) => 2 * k ≤ c.val ∧ c.val < 3 * k), N i c) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun c hc => ?_
    simp [canonEntry]; simp at hc; omega
  have s23 : ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val),
      N i c * canonEntry k ⟨2, by omega⟩ c =
      ∑ c ∈ univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val), N i c :=
    sum_congr rfl fun c hc => by simp [canonEntry]; simp at hc; omega
  rw [s0, s01, s02, s03] at o0
  rw [s10, s11, s12, s13] at o1
  rw [s20, s21, s22, s23] at o2
  rw [sum_four_blocks k]
  linarith

lemma sum_eq_card_mul_const {α : Type*} (s : Finset α) (f : α → ℚ) (v : ℚ)
    (h : ∀ c ∈ s, f c = v) : ∑ c ∈ s, f c = s.card * v := by
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

/-- First 3 rows of a 3-normalized matrix have row sum 0. -/
lemma first3_row_sum {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (h3 : IsThreeNormalized k N) (r : Fin 3) (hr : r.val < 4 * k) :
    ∑ c : Fin (4 * k), N ⟨r.val, hr⟩ c = 0 := by
  have heq : ∑ c : Fin (4 * k), N ⟨r.val, hr⟩ c = ∑ c : Fin (4 * k), canonEntry k r c :=
    sum_congr rfl fun c _ => h3 r hr c
  rw [heq, sum_four_blocks k]
  rcases r with ⟨r, hr3⟩
  interval_cases r
  · rw [sum_eq_card_mul_const _ _ 1 (fun c hc => by simp at hc; simp [canonEntry]; omega),
        sum_eq_card_mul_const _ _ 1 (fun c hc => by simp at hc; simp [canonEntry]; omega),
        sum_eq_card_mul_const _ _ (-1) (fun c hc => by simp at hc; simp [canonEntry]; omega),
        sum_eq_card_mul_const _ _ (-1) (fun c hc => by simp at hc; simp [canonEntry]; omega),
        card_block0, card_block1, card_block2, card_block3]; ring
  · rw [sum_eq_card_mul_const _ _ 1 (fun c hc => by simp at hc; simp [canonEntry, hc]),
        sum_eq_card_mul_const _ _ (-1) (fun c hc => by simp at hc; simp [canonEntry]; omega),
        sum_eq_card_mul_const _ _ 1 (fun c hc => by simp at hc; simp [canonEntry, hc]),
        sum_eq_card_mul_const _ _ (-1) (fun c hc => by simp at hc; simp [canonEntry]; omega),
        card_block0, card_block1, card_block2, card_block3]; ring
  · rw [sum_eq_card_mul_const _ _ 1 (fun c hc => by simp at hc; simp [canonEntry, hc]),
        sum_eq_card_mul_const _ _ (-1) (fun c hc => by simp at hc; simp [canonEntry]; omega),
        sum_eq_card_mul_const _ _ (-1) (fun c hc => by simp at hc; simp [canonEntry]; omega),
        sum_eq_card_mul_const _ _ 1 (fun c hc => by simp at hc; simp [canonEntry, hc]),
        card_block0, card_block1, card_block2, card_block3]; ring

/-- `N'` is also Hadamard: `N' * N'ᵀ = (4 * k) • 1`. -/
lemma matN'_orth {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (hH : N * Nᵀ = (4 * k : ℚ) • 1) :
    matN' k N * (matN' k N)ᵀ = (4 * k : ℚ) • 1 := by
  have hd : Matrix.diagonal (colSign k) * Matrix.diagonal (colSign k) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
        ↓reduceIte, colSign]; split_ifs <;> norm_num
    · simp [Matrix.mul_diagonal, hij]
  calc matN' k N * (matN' k N)ᵀ
      = N * Matrix.diagonal (colSign k) * (Matrix.diagonal (colSign k) * Nᵀ) := by
          simp [matN', Matrix.transpose_mul, Matrix.diagonal_transpose]
    _ = N * (Matrix.diagonal (colSign k) * Matrix.diagonal (colSign k)) * Nᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (colSign k))]
    _ = N * Nᵀ := by rw [hd, Matrix.mul_one]
    _ = (4 * k : ℚ) • 1 := hH

/-- Exact determinant of `N'` relative to `N`: `(det N')^2 = (det N)^2 = (4*k)^(4*k)`. -/
lemma matN'_det_sq {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (hH : N * Nᵀ = (4 * k : ℚ) • 1) :
    (matN' k N).det ^ 2 = (4 * k : ℚ) ^ (4 * k) := by
  have h := congrArg Matrix.det (matN'_orth hH)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one] at h
  simpa [sq] using h

/-- Explicit inverse of `N'` when `k > 0`: `(N')⁻¹ = (4 * k)⁻¹ • N'ᵀ`. -/
lemma matN'_inv {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (hk : 0 < k) (hH : N * Nᵀ = (4 * k : ℚ) • 1) :
    (matN' k N)⁻¹ = ((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ := by
  have hk0 : (4 * k : ℚ) ≠ 0 := by positivity
  have hmul : matN' k N * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) = 1 := by
    rw [Matrix.mul_smul, matN'_orth hH, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  exact Matrix.inv_eq_right_inv hmul

/-- Helper: entry of `N'` in terms of `N`. -/
lemma matN'_apply (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) (i j : Fin (4 * k)) :
    matN' k N i j = N i j * colSign k j := by
  simp [matN', Matrix.mul_diagonal]

/-- The 4 exact bilinear sums of `N'` needed for the 2×2 Schur complement! -/
lemma four_sums {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (hk : 0 < k) (hH : N * Nᵀ = (4 * k : ℚ) • 1) (h3 : IsThreeNormalized k N) :
    (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), e3 k i * matN' k N i j * ek k j = -(3 * k : ℚ)) ∧
    (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), matN' k N i j * ek k j = -(3 * k : ℚ) - excess N / 4) ∧
    (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), e3 k i * matN' k N i j = -(6 * k : ℚ)) ∧
    (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), matN' k N i j = -(6 * k : ℚ) + excess N / 2) := by
  have hrow03 (r : Fin 3) :
      ∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N ⟨r.val, by omega⟩ j = k := by
    have h1 : ∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N ⟨r.val, by omega⟩ j =
        ∑ _j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), (1 : ℚ) := by
      refine sum_congr rfl fun c hc => ?_
      rw [h3 r (by omega) c]
      simp at hc
      rcases r with ⟨rv, hrv⟩
      interval_cases rv
      · simp [canonEntry]; omega
      · simp [canonEntry, hc]
      · simp [canonEntry, hc]
    rw [h1, sum_const, card_block0, nsmul_eq_mul, mul_one]
  -- For any row i: sum_j N'[i,j] * ek[j] = - sum_{j < k} N[i,j]
  have sum_ek (i : Fin (4 * k)) :
      ∑ j : Fin (4 * k), matN' k N i j * ek k j =
        -(∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i j) := by
    rw [← sum_neg_distrib, ← sum_filter_add_sum_filter_not univ (fun c : Fin (4 * k) => c.val < k)]
    have h2 : ∑ j ∈ univ.filter (fun c : Fin (4 * k) => ¬c.val < k), matN' k N i j * ek k j = 0 :=
      sum_eq_zero fun j hj => by simp [ek]; simp at hj; omega
    rw [h2, add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp only [matN'_apply, colSign, ek]; simp at hj; simp [hj]
  -- For any row i: sum_j N'[i,j] = (sum_j N[i,j]) - 2 * sum_{j < k} N[i,j]
  have sum_all (i : Fin (4 * k)) :
      ∑ j : Fin (4 * k), matN' k N i j =
        (∑ j : Fin (4 * k), N i j) -
        2 * (∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i j) := by
    rw [← sum_filter_add_sum_filter_not univ (fun c : Fin (4 * k) => c.val < k) (fun j => matN' k N i j),
      ← sum_filter_add_sum_filter_not univ (fun c : Fin (4 * k) => c.val < k) (fun j => N i j)]
    have h1 : ∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), matN' k N i j =
        -(∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i j) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun j hj => ?_
      simp only [matN'_apply, colSign]; simp at hj; simp [hj]
    have h2 : ∑ j ∈ univ.filter (fun c : Fin (4 * k) => ¬c.val < k), matN' k N i j =
        ∑ j ∈ univ.filter (fun c : Fin (4 * k) => ¬c.val < k), N i j := by
      refine sum_congr rfl fun j hj => ?_
      simp only [matN'_apply, colSign]; simp at hj; simp [hj]
    rw [h1, h2]; ring
  -- Split any sum over i : Fin (4*k) into i < 3 and 3 <= i
  have split3 (g : Fin (4 * k) → ℚ) :
      ∑ i : Fin (4 * k), g i =
        g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ +
        ∑ i ∈ univ.filter (fun i : Fin (4 * k) => ¬i.val < 3), g i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin (4 * k) => i.val < 3)]
    have hf : univ.filter (fun i : Fin (4 * k) => i.val < 3) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext ⟨v, hv⟩; simp [Fin.ext_iff]; omega
    rw [hf, sum_insert (by simp), sum_insert (by simp), sum_singleton]
    ring
  have split3_e3 (g : Fin (4 * k) → ℚ) :
      ∑ i : Fin (4 * k), e3 k i * g i =
        g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
    rw [split3 (fun i => e3 k i * g i)]
    have hrest : ∑ i ∈ univ.filter (fun i : Fin (4 * k) => ¬i.val < 3), e3 k i * g i = 0 :=
      sum_eq_zero fun i hi => by simp [e3]; simp at hi; omega
    rw [hrest, add_zero]
    simp [e3]
  have ex_rest :
      ∑ i ∈ univ.filter (fun i : Fin (4 * k) => ¬i.val < 3), (∑ j : Fin (4 * k), N i j) =
        excess N := by
    unfold excess
    rw [split3 (fun i => ∑ j : Fin (4 * k), N i j)]
    rw [first3_row_sum h3 ⟨0, by omega⟩, first3_row_sum h3 ⟨1, by omega⟩,
      first3_row_sum h3 ⟨2, by omega⟩]
    ring
  have ek_rest :
      ∑ i ∈ univ.filter (fun i : Fin (4 * k) => ¬i.val < 3),
        (∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i j) = excess N / 4 := by
    have h4 : 4 * (∑ i ∈ univ.filter (fun i : Fin (4 * k) => ¬i.val < 3),
        (∑ j ∈ univ.filter (fun c : Fin (4 * k) => c.val < k), N i j)) = excess N := by
      rw [mul_sum, ← ex_rest]
      refine sum_congr rfl fun i hi => prop_2_9 hk hH h3 i (by simp at hi; omega)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Sum 1: sum_{i,j} e3[i] * N'[i,j] * ek[j] = -3k
    have h1 : (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), e3 k i * matN' k N i j * ek k j) =
        ∑ i : Fin (4 * k), e3 k i * (∑ j : Fin (4 * k), matN' k N i j * ek k j) :=
      sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h1, split3_e3]
    rw [sum_ek, sum_ek, sum_ek, hrow03 ⟨0, by omega⟩, hrow03 ⟨1, by omega⟩, hrow03 ⟨2, by omega⟩]
    ring
  · -- Sum 2: sum_{i,j} N'[i,j] * ek[j] = -3k - ex/4
    rw [split3 (fun i => ∑ j : Fin (4 * k), matN' k N i j * ek k j)]
    simp_rw [sum_ek]
    rw [hrow03 ⟨0, by omega⟩, hrow03 ⟨1, by omega⟩, hrow03 ⟨2, by omega⟩, sum_neg_distrib, ek_rest]
    ring
  · -- Sum 3: sum_{i,j} e3[i] * N'[i,j] = -6k
    have h3s : (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), e3 k i * matN' k N i j) =
        ∑ i : Fin (4 * k), e3 k i * (∑ j : Fin (4 * k), matN' k N i j) :=
      sum_congr rfl fun i _ => by rw [mul_sum]
    rw [h3s, split3_e3]
    simp_rw [sum_all]
    rw [first3_row_sum h3 ⟨0, by omega⟩, first3_row_sum h3 ⟨1, by omega⟩,
      first3_row_sum h3 ⟨2, by omega⟩,
      hrow03 ⟨0, by omega⟩, hrow03 ⟨1, by omega⟩, hrow03 ⟨2, by omega⟩]
    ring
  · -- Sum 4: sum_{i,j} N'[i,j] = -6k + ex/2
    rw [split3 (fun i => ∑ j : Fin (4 * k), matN' k N i j)]
    simp_rw [sum_all]
    rw [first3_row_sum h3 ⟨0, by omega⟩, first3_row_sum h3 ⟨1, by omega⟩,
      first3_row_sum h3 ⟨2, by omega⟩,
      hrow03 ⟨0, by omega⟩, hrow03 ⟨1, by omega⟩, hrow03 ⟨2, by omega⟩,
      sum_sub_distrib, ← mul_sum, ex_rest, ek_rest]
    ring

/-- **Orrick–Solomon Theorem 3.1 (2007), proved via 2×2 Block Schur Complement:**
    For any 3-normalized Hadamard matrix `N` of order `4 * k` (`k > 0`),
      `(det Γ(N))^2 = (4 * k)^(4 * k) * (2 + excess N / (4 * k))^2`. -/
theorem orrick_solomon_thm31 {N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ}
    (hk : 0 < k) (hH : N * Nᵀ = (4 * k : ℚ) • 1) (h3 : IsThreeNormalized k N) :
    (gammaMatrix k N).det ^ 2 = ((4 * k : ℚ) ^ (4 * k)) * (2 + excess N / (4 * k : ℚ)) ^ 2 := by
  have hk0 : (4 * k : ℚ) ≠ 0 := by positivity
  -- Auxiliary (2 + 4k) × (2 + 4k) block matrix B = [ I_2, V; U, N' ]
  -- where V = [-ekᵀ; -1ᵀ], U = [2*e3, 1].
  let A2 : Matrix (Fin 2) (Fin 2) ℚ := 1
  let V : Matrix (Fin 2) (Fin (4 * k)) ℚ := Matrix.of fun r j =>
    if r.val = 0 then -ek k j else -1
  let U : Matrix (Fin (4 * k)) (Fin 2) ℚ := Matrix.of fun i c =>
    if c.val = 0 then 2 * e3 k i else 1
  let B : Matrix (Fin 2 ⊕ Fin (4 * k)) (Fin 2 ⊕ Fin (4 * k)) ℚ :=
    Matrix.fromBlocks A2 V U (matN' k N)
  -- Step 1: det(B) = det(Γ(N)) by eliminating row/col (Sum.inl 0) via Schur complement!
  -- More directly: view B as fromBlocks of 1×1 top-left (entry 1) and (Unit ⊕ Fin 4k) bottom-right!
  let eEquiv : Fin 2 ⊕ Fin (4 * k) ≃ Unit ⊕ (Unit ⊕ Fin (4 * k)) :=
    { toFun := fun x => match x with
        | Sum.inl ⟨0, _⟩ => Sum.inl ()
        | Sum.inl ⟨1, _⟩ => Sum.inr (Sum.inl ())
        | Sum.inr i => Sum.inr (Sum.inr i)
      invFun := fun y => match y with
        | Sum.inl () => Sum.inl ⟨0, by omega⟩
        | Sum.inr (Sum.inl ()) => Sum.inl ⟨1, by omega⟩
        | Sum.inr (Sum.inr i) => Sum.inr i
      left_inv := fun x => by
        rcases x with i | i
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun y => by rcases y with ⟨⟩ | (⟨⟩ | i) <;> rfl }
  let B' := B.submatrix eEquiv.symm eEquiv.symm
  have hdet_eq : B.det = B'.det := (Matrix.det_reindex_self eEquiv B).symm
  have hB'_blocks : B' = Matrix.fromBlocks
      (1 : Matrix Unit Unit ℚ)
      (Matrix.of fun (_ : Unit) (y : Unit ⊕ Fin (4 * k)) =>
        match y with | Sum.inl () => 0 | Sum.inr j => -ek k j)
      (Matrix.of fun (x : Unit ⊕ Fin (4 * k)) (_ : Unit) =>
        match x with | Sum.inl () => 0 | Sum.inr i => 2 * e3 k i)
      (Matrix.fromBlocks (Matrix.of fun _ _ => (1 : ℚ)) (Matrix.of fun _ _ => (-1 : ℚ))
        (Matrix.of fun _ _ => (1 : ℚ)) (matN' k N)) := by
    ext x y
    rcases x with ⟨⟩ | (⟨⟩ | i) <;> rcases y with ⟨⟩ | (⟨⟩ | j) <;>
      simp [B', B, eEquiv, A2, V, U, Matrix.fromBlocks]
  have hdet_B_gamma : B.det = (gammaMatrix k N).det := by
    let _ : Invertible (1 : Matrix Unit Unit ℚ) := invertibleOne
    rw [hdet_eq, hB'_blocks, Matrix.det_fromBlocks₁₁]
    rw [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one]
    congr 1
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [gammaMatrix, matN'', Matrix.fromBlocks, Matrix.mul_apply]
  -- Step 2: Compute det(B) via det_fromBlocks₂₂ (eliminating N')!
  have hN'_mul_right : matN' k N * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) = 1 := by
    rw [Matrix.mul_smul, matN'_orth hH, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  have hN'_mul_left : (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * matN' k N = 1 :=
    mul_eq_one_comm.mp hN'_mul_right
  let _ : Invertible (matN' k N) := ⟨((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ, hN'_mul_left, hN'_mul_right⟩
  have hdet_B_schur : B.det = (matN' k N).det *
      (A2 - V * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * U).det := by
    have h := Matrix.det_fromBlocks₂₂ A2 V U (matN' k N)
    simpa only [invOf_eq_nonsing_inv, matN'_inv hk hH] using h
  -- Step 3: Evaluate all 4 entries of S := A2 - V * ((4k)⁻¹ • N'ᵀ) * U!
  have hS_eval : (A2 - V * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * U).det =
      -(2 + excess N / (4 * k : ℚ)) := by
    obtain ⟨hs1, hs2, hs3, hs4⟩ := four_sums hk hH h3
    rw [Matrix.det_fin_two]
    have e00 : (A2 - V * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * U) 0 0 = -1 / 2 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        A2, V, U, Matrix.one_apply, ↓reduceIte, Matrix.of_apply, smul_eq_mul, Fin.val_zero]
      have hsum : (∑ x : Fin (4 * k), (∑ y : Fin (4 * k), -ek k y * ((4 * k : ℚ)⁻¹ * matN' k N x y)) * (2 * e3 k x)) =
          -(2 * (4 * k : ℚ)⁻¹) * (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), e3 k i * matN' k N i j * ek k j) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hsum, hs1]; field_simp; ring
    have e01 : (A2 - V * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * U) 0 1 = -3 / 4 - excess N / (16 * k) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        A2, V, U, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Matrix.of_apply,
        smul_eq_mul, Fin.val_zero, Fin.val_one, one_ne_zero]
      have hsum : (∑ x : Fin (4 * k), (∑ y : Fin (4 * k), -ek k y * ((4 * k : ℚ)⁻¹ * matN' k N x y)) * 1) =
          -(4 * k : ℚ)⁻¹ * (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), matN' k N i j * ek k j) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_one, mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hsum, hs2]; field_simp; ring
    have e10 : (A2 - V * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * U) 1 0 = -3 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        A2, V, U, Matrix.one_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.of_apply,
        smul_eq_mul, Fin.val_zero, Fin.val_one, one_ne_zero]
      have hsum : (∑ x : Fin (4 * k), (∑ y : Fin (4 * k), -1 * ((4 * k : ℚ)⁻¹ * matN' k N x y)) * (2 * e3 k x)) =
          -(2 * (4 * k : ℚ)⁻¹) * (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), e3 k i * matN' k N i j) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hsum, hs3]; field_simp; ring
    have e11 : (A2 - V * (((4 * k : ℚ)⁻¹) • (matN' k N)ᵀ) * U) 1 1 = -1 / 2 + excess N / (8 * k) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        A2, V, U, Matrix.one_apply, ↓reduceIte, Matrix.of_apply, smul_eq_mul, Fin.val_one,
        one_ne_zero]
      have hsum : (∑ x : Fin (4 * k), (∑ y : Fin (4 * k), -1 * ((4 * k : ℚ)⁻¹ * matN' k N x y)) * 1) =
          -(4 * k : ℚ)⁻¹ * (∑ i : Fin (4 * k), ∑ j : Fin (4 * k), matN' k N i j) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_one, mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hsum, hs4]; field_simp; ring
    rw [e00, e01, e10, e11]
    field_simp
    ring
  rw [← hdet_B_gamma, hdet_B_schur, hS_eval, mul_pow, matN'_det_sq hH, neg_sq]

end OverRat

section OverInt

/-- Integer version of excess, 3-normalization, and `Γ(N)`. -/
def excessInt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j

def canonEntryInt (k : ℕ) (r : Fin 3) (c : Fin (4 * k)) : ℤ :=
  match r.val with
  | 0 => if c.val < 2 * k then 1 else -1
  | 1 => if c.val < k ∨ (2 * k ≤ c.val ∧ c.val < 3 * k) then 1 else -1
  | _ => if c.val < k ∨ 3 * k ≤ c.val then 1 else -1

def IsThreeNormalizedInt (k : ℕ) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) : Prop :=
  ∀ (r : Fin 3) (hr : r.val < 4 * k) (c : Fin (4 * k)),
    N ⟨r.val, hr⟩ c = canonEntryInt k r c

def gammaMatrixInt (k : ℕ) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) :
    Matrix (Unit ⊕ Fin (4 * k)) (Unit ⊕ Fin (4 * k)) ℤ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ => (1 : ℤ))
    (Matrix.of fun _ _ => (-1 : ℤ))
    (Matrix.of fun _ _ => (1 : ℤ))
    (Matrix.of fun i j =>
      if i.val < 3 ∧ j.val < k then 1
      else if j.val < k then -N i j
      else N i j)

/-- **Exact Integer Corollary of Orrick–Solomon Theorem 3.1:**
    For any 3-normalized integer Hadamard matrix `N` of order `4 * k` (`k > 0`) with
    `2 * (4 * k) + excessInt N = 4 * μ` (`μ ≥ 0`), the exact integer determinant of `Γ(N)` is
      `|(gammaMatrixInt k N).det| = 2 ^ (4 * k) * μ * k ^ (2 * k - 1)`. -/
theorem orrick_solomon_int_abs_det {k : ℕ} (hk : 0 < k)
    (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ)
    (hH : N * Nᵀ = (4 * k : ℤ) • 1)
    (h3 : IsThreeNormalizedInt k N)
    {μ : ℤ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ = 2 * (4 * k : ℤ) + excessInt N) :
    |(gammaMatrixInt k N).det| = (2 : ℤ) ^ (4 * k) * μ * (k : ℤ) ^ (2 * k - 1) := by
  let Nq : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ := N.map (Int.castRingHom ℚ)
  have hHq : Nq * Nqᵀ = (4 * k : ℚ) • 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hH i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hij ⊢
    simp only [Nq, Matrix.map_apply, eq_intCast]
    by_cases h : i = j <;> simp [h] at hij ⊢ <;> exact_mod_cast hij
  have h3q : IsThreeNormalized k Nq := fun r hr c => by
    have hrc := congrArg (Int.cast : ℤ → ℚ) (h3 r hr c)
    simp only [Nq, Matrix.map_apply, eq_intCast]
    rw [hrc]
    rcases r with ⟨rv, hrv⟩
    interval_cases rv <;> simp [canonEntry, canonEntryInt]
  have hmap : (gammaMatrixInt k N).map (Int.castRingHom ℚ) = gammaMatrix k Nq := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · simp [gammaMatrixInt, gammaMatrix]
    · simp [gammaMatrixInt, gammaMatrix]
    · simp [gammaMatrixInt, gammaMatrix]
    · simp only [Matrix.map_apply, gammaMatrixInt, gammaMatrix, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, matN'', Matrix.add_apply, matN'_apply, colSign, e3, ek, Nq, eq_intCast]
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < k
      · have hNij : N i j = 1 := by
          rcases i with ⟨iv, hiv⟩
          have hr : N ⟨iv, hiv⟩ j = canonEntryInt k ⟨iv, hi⟩ j := h3 ⟨iv, hi⟩ hiv j
          rw [hr]
          interval_cases iv
          · simp [canonEntryInt]; omega
          · simp [canonEntryInt, hj]
          · simp [canonEntryInt, hj]
        simp [hi, hj, hNij]; ring
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  have hdet_cast : ((gammaMatrixInt k N).det : ℚ) = (gammaMatrix k Nq).det := by
    rw [← hmap]
    exact RingHom.map_det (Int.castRingHom ℚ) (gammaMatrixInt k N)
  have hex_cast : excess Nq = (excessInt N : ℚ) := by
    simp [excess, excessInt, Nq]
  have hsq_q := orrick_solomon_thm31 hk hHq h3q
  rw [← hdet_cast, hex_cast] at hsq_q
  have hμq : (4 : ℚ) * (μ : ℚ) = 2 * (4 * k : ℚ) + (excessInt N : ℚ) := by exact_mod_cast hμ
  have hk0 : (4 * k : ℚ) ≠ 0 := by positivity
  have hrhs_q : ((4 * k : ℚ) ^ (4 * k)) * (2 + (excessInt N : ℚ) / (4 * k : ℚ)) ^ 2 =
      (((2 : ℤ) ^ (4 * k) * μ * (k : ℤ) ^ (2 * k - 1) : ℤ) : ℚ) ^ 2 := by
    have hfac : 2 + (excessInt N : ℚ) / (4 * k : ℚ) = (μ : ℚ) / (k : ℚ) := by
      field_simp; linarith
    rw [hfac]
    have hpow : (4 * k : ℚ) ^ (4 * k) = ((2 : ℚ) ^ (4 * k)) ^ 2 * ((k : ℚ) ^ (2 * k)) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have : (4 : ℚ) ^ (4 * k) = (2 : ℚ) ^ (4 * k * 2) := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
      rw [this]; ring_nf
    have hk2 : (k : ℚ) ^ (2 * k) = (k : ℚ) ^ (2 * k - 1) * (k : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    push_cast
    rw [hpow, hk2]
    field_simp
  rw [hrhs_q] at hsq_q
  have hsq_z : (gammaMatrixInt k N).det ^ 2 =
      ((2 : ℤ) ^ (4 * k) * μ * (k : ℤ) ^ (2 * k - 1)) ^ 2 := by
    exact_mod_cast hsq_q
  have hnonneg_rhs : 0 ≤ (2 : ℤ) ^ (4 * k) * μ * (k : ℤ) ^ (2 * k - 1) := by positivity
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq_z
  rwa [abs_of_nonneg hnonneg_rhs] at habs



section EndToEndBitCertificate

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Ultra-fast 64-bit bit-parallel SWAR popcount (pure kernel-reducible UInt64 ops). -/
def pop64 (x : UInt64) : Nat :=
  let m1  : UInt64 := 0x5555555555555555
  let m2  : UInt64 := 0x3333333333333333
  let m4  : UInt64 := 0x0f0f0f0f0f0f0f0f
  let m8  : UInt64 := 0x00ff00ff00ff00ff
  let m16 : UInt64 := 0x0000ffff0000ffff
  let m32 : UInt64 := 0x00000000ffffffff
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x3 := (x2 &&& m4) + ((x2 >>> 4) &&& m4)
  let x4 := (x3 &&& m8) + ((x3 >>> 8) &&& m8)
  let x5 := (x4 &&& m16) + ((x4 >>> 16) &&& m16)
  ((x5 &&& m32) + ((x5 >>> 32) &&& m32)).toNat

def pop128 (r : UInt64 × UInt64) : Nat := pop64 r.1 + pop64 r.2

/-- Combine `(lo, hi : UInt64)` into a 128-bit `Nat`. -/
def pairToNat (r : UInt64 × UInt64) : Nat := r.1.toNat + 2 ^ 64 * r.2.toNat

private def pack (w N : Nat) (f : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range N, f k * 2 ^ (k * w)

private def laneMask (w N : Nat) : Nat :=
  pack (2 * w) N (fun _ => 2 ^ w - 1)

private lemma pack_lt (w N : Nat) (f : Nat → Nat) (hf : ∀ k < N, f k < 2 ^ w) :
    pack w N f < 2 ^ (N * w) := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    have h1 : pack w N f < 2 ^ (N * w) := ih (fun k hk => hf k (by omega))
    have h2 : f N + 1 ≤ 2 ^ w := hf N (by omega)
    have h3 : (f N + 1) * 2 ^ (N * w) ≤ 2 ^ w * 2 ^ (N * w) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ w * 2 ^ (N * w) = 2 ^ ((N + 1) * w) := by
      rw [← Nat.pow_add]; congr 1; ring
    have h5 : 2 ^ (N * w) + f N * 2 ^ (N * w) = (f N + 1) * 2 ^ (N * w) := by ring
    unfold pack at h1 ⊢
    rw [Finset.sum_range_succ]
    omega

private lemma pack_testBit (w N : Nat) (hw : 0 < w) (f : Nat → Nat) (hf : ∀ k < N, f k < 2 ^ w)
    (i : Nat) :
    (pack w N f).testBit i = if i / w < N then (f (i / w)).testBit (i % w) else false := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    have hlt : pack w N f < 2 ^ (N * w) := pack_lt w N f (fun k hk => hf k (by omega))
    have hsum : pack w (N + 1) f = pack w N f + (f N <<< (N * w)) := by
      unfold pack; rw [Finset.sum_range_succ, Nat.shiftLeft_eq]
    have hor : pack w N f + (f N <<< (N * w)) = pack w N f ||| (f N <<< (N * w)) := by
      rw [Nat.add_comm, Nat.or_comm]
      exact Nat.shiftLeft_add_eq_or_of_lt hlt (f N)
    rw [hsum, hor, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun k hk => hf k (by omega))]
    have hdiv := Nat.div_add_mod i w
    have hmod : i % w < w := Nat.mod_lt i hw
    by_cases hltN : i / w < N
    · have hi1 : i / w < N + 1 := by omega
      have hge : ¬(N * w ≤ i) := by
        have : w * (i / w + 1) ≤ w * N := Nat.mul_le_mul_left w (by omega)
        nlinarith
      simp [hltN, hi1, hge]
    · by_cases heq : i / w = N
      · have hdiv' : w * N + i % w = i := by rwa [heq] at hdiv
        have hge : N * w ≤ i := by rw [Nat.mul_comm]; omega
        have hsub : i - N * w = i % w := by rw [Nat.mul_comm]; omega
        simp [hge, hsub, heq]
      · have hi1 : ¬(i / w < N + 1) := by omega
        have hgt : N + 1 ≤ i / w := by omega
        have hmul : w * (N + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w hgt
        have hmul2 : w * (N + 1) = N * w + w := by ring
        have hge : N * w ≤ i := by omega
        have hge2 : w ≤ i - N * w := by omega
        have hzero : (f N).testBit (i - N * w) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf N (by omega)) (Nat.pow_le_pow_right (by omega) hge2))
        simp [hltN, hi1, hge, hzero]

private lemma laneMask_testBit (w N : Nat) (hw : 0 < w) (i : Nat) :
    (laneMask w N).testBit i = (decide (i / (2 * w) < N) && decide (i % (2 * w) < w)) := by
  unfold laneMask
  have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [pack_testBit (2 * w) N (by omega) (fun _ => 2 ^ w - 1) (fun _ _ => hlt)]
  by_cases hq : i / (2 * w) < N
  · simp [hq, Nat.testBit_two_pow_sub_one]
  · simp [hq]

private lemma pack_and_laneMask (w N : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ k < 2 * N, f k < 2 ^ w) :
    pack w (2 * N) f &&& laneMask w N = pack (2 * w) N (fun k => f (2 * k)) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hf2 : ∀ k < N, f (2 * k) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_and, pack_testBit w (2 * N) hw f hf, laneMask_testBit w N hw,
    pack_testBit (2 * w) N (by omega) _ hf2]
  set q := i / (2 * w)
  set r := i % (2 * w)
  have hdiv : (2 * w) * q + r = i := Nat.div_add_mod i (2 * w)
  have hrmod : r < 2 * w := Nat.mod_lt i (by omega)
  by_cases hr : r < w
  · have hqi : i / w = 2 * q := by
      have : i = r + w * (2 * q) := by linarith
      rw [this, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hr]; omega
    have hri : i % w = r := by
      have : i = r + w * (2 * q) := by linarith
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    by_cases hq : q < N
    · have h2q : 2 * q < 2 * N := by omega
      simp [hq, hr, hqi, hri, h2q]
    · have h2q : ¬(2 * q < 2 * N) := by omega
      simp [hq, hr, hqi, h2q]
  · by_cases hq : q < N
    · have hzero : (f (2 * q)).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (2 * q) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hq, hr, hzero]
    · simp [hq, hr]

private lemma pack_shr_and_laneMask (w N : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ k < 2 * N, f k < 2 ^ w) :
    (pack w (2 * N) f >>> w) &&& laneMask w N = pack (2 * w) N (fun k => f (2 * k + 1)) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hf2 : ∀ k < N, f (2 * k + 1) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k + 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_and, Nat.testBit_shiftRight, pack_testBit w (2 * N) hw f hf,
    laneMask_testBit w N hw, pack_testBit (2 * w) N (by omega) _ hf2]
  set q := i / (2 * w)
  set r := i % (2 * w)
  have hdiv : (2 * w) * q + r = i := Nat.div_add_mod i (2 * w)
  have hrmod : r < 2 * w := Nat.mod_lt i (by omega)
  by_cases hr : r < w
  · have hqi : (w + i) / w = 2 * q + 1 := by
      have : w + i = r + w * (2 * q + 1) := by linarith
      rw [this, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hr]; omega
    have hri : (w + i) % w = r := by
      have : w + i = r + w * (2 * q + 1) := by linarith
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    by_cases hq : q < N
    · have h2q : 2 * q + 1 < 2 * N := by omega
      simp [hq, hr, hqi, hri, h2q]
    · have h2q : ¬(2 * q + 1 < 2 * N) := by omega
      simp [hq, hr, hqi, h2q]
  · by_cases hq : q < N
    · have hzero : (f (2 * q + 1)).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (2 * q + 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hq, hr, hzero]
    · simp [hq, hr]

private lemma swar_step (w N : Nat) (hw : 0 < w) (h64 : 2 * N * w = 64)
    (a m : UInt64) (f : Nat → Nat)
    (ha : a.toNat = pack w (2 * N) f)
    (hm : m.toNat = laneMask w N)
    (hf : ∀ k < 2 * N, f k < 2 ^ w)
    (hsum : ∀ k < N, f (2 * k) + f (2 * k + 1) < 2 ^ (2 * w)) :
    ((a &&& m) + ((a >>> w.toUInt64) &&& m)).toNat =
      pack (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) := by
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this; omega
  have hw64 : w < 64 := by nlinarith
  have hw_nat : w.toUInt64.toNat = w := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hL : (a &&& m).toNat = pack (2 * w) N (fun k => f (2 * k)) := by
    change a.toNat &&& m.toNat = _
    rw [ha, hm, pack_and_laneMask w N hw f hf]
  have hR : ((a >>> w.toUInt64) &&& m).toNat = pack (2 * w) N (fun k => f (2 * k + 1)) := by
    change (a >>> w.toUInt64).toNat &&& m.toNat = _
    rw [UInt64.toNat_shiftRight, hw_nat, Nat.mod_eq_of_lt hw64, ha, hm,
      pack_shr_and_laneMask w N hw f hf]
  have hadd : pack (2 * w) N (fun k => f (2 * k)) + pack (2 * w) N (fun k => f (2 * k + 1)) =
      pack (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) := by
    unfold pack; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hlt64 : pack (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) < 2 ^ 64 := by
    have h1 := pack_lt (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) hsum
    have h2 : N * (2 * w) = 64 := by linarith
    rwa [h2] at h1
  rw [UInt64.toNat_add, hL, hR, hadd, Nat.mod_eq_of_lt hlt64]

private def bitSum (x : UInt64) (w k : Nat) : Nat :=
  ∑ i ∈ Finset.range w, if x.toNat.testBit (k * w + i) then 1 else 0

private lemma bitSum_le (x : UInt64) (w k : Nat) : bitSum x w k ≤ w := by
  unfold bitSum
  calc ∑ i ∈ Finset.range w, (if x.toNat.testBit (k * w + i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range w, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = w := by simp

private lemma bitSum_double (x : UInt64) (w k : Nat) :
    bitSum x w (2 * k) + bitSum x w (2 * k + 1) = bitSum x (2 * w) k := by
  unfold bitSum
  rw [show 2 * w = w + w by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * k * w + i = k * (w + w) + i by ring]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (2 * k + 1) * w + i = k * (w + w) + (w + i) by ring]

private lemma u64_eq_pack1 (x : UInt64) : x.toNat = pack 1 64 (bitSum x 1) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hf : ∀ k < 64, bitSum x 1 k < 2 ^ 1 := fun k _ => by
    have := bitSum_le x 1 k; omega
  rw [pack_testBit 1 64 (by omega) _ hf]
  simp only [Nat.div_one, Nat.mod_one, bitSum, Finset.sum_range_one, mul_one, add_zero]
  by_cases hi : i < 64
  · simp only [hi, ↓reduceIte]
    cases x.toNat.testBit i <;> rfl
  · simp only [hi, ↓reduceIte]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

lemma pop64_eq_sum (x : UInt64) :
    pop64 x = ∑ i ∈ Finset.range 64, if x.toNat.testBit i then 1 else 0 := by
  unfold pop64
  dsimp only
  have hm1  : (0x5555555555555555 : UInt64).toNat = laneMask 1 32 := by decide
  have hm2  : (0x3333333333333333 : UInt64).toNat = laneMask 2 16 := by decide
  have hm4  : (0x0f0f0f0f0f0f0f0f : UInt64).toNat = laneMask 4 8  := by decide
  have hm8  : (0x00ff00ff00ff00ff : UInt64).toNat = laneMask 8 4  := by decide
  have hm16 : (0x0000ffff0000ffff : UInt64).toNat = laneMask 16 2 := by decide
  have hm32 : (0x00000000ffffffff : UInt64).toNat = laneMask 32 1 := by decide
  have hb (w : Nat) (hw : w < 2 ^ w) (k : Nat) : bitSum x w k < 2 ^ w :=
    lt_of_le_of_lt (bitSum_le x w k) hw
  have hstep (w N : Nat) (hw : 0 < w) (h64 : 2 * N * w = 64) (hw1 : w < 2 ^ w)
      (hw2 : 2 * w < 2 ^ (2 * w)) (a m : UInt64)
      (ha : a.toNat = pack w (2 * N) (bitSum x w)) (hm : m.toNat = laneMask w N) :
      ((a &&& m) + ((a >>> w.toUInt64) &&& m)).toNat = pack (2 * w) N (bitSum x (2 * w)) := by
    have h := swar_step w N hw h64 a m (bitSum x w) ha hm (fun k _ => hb w hw1 k)
      (fun k _ => by rw [bitSum_double]; exact hb (2 * w) hw2 k)
    rw [h]; unfold pack
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only; rw [bitSum_double]
  let m1  : UInt64 := 0x5555555555555555
  let m2  : UInt64 := 0x3333333333333333
  let m4  : UInt64 := 0x0f0f0f0f0f0f0f0f
  let m8  : UInt64 := 0x00ff00ff00ff00ff
  let m16 : UInt64 := 0x0000ffff0000ffff
  let m32 : UInt64 := 0x00000000ffffffff
  have hx1 : ((x &&& m1) + ((x >>> (1 : UInt64)) &&& m1)).toNat = pack 2 32 (bitSum x 2) := by
    have h := hstep 1 32 (by omega) (by omega) (by omega) (by omega) x m1 (u64_eq_pack1 x) hm1
    exact h
  set x1 : UInt64 := (x &&& m1) + ((x >>> (1 : UInt64)) &&& m1)
  have hx2 : ((x1 &&& m2) + ((x1 >>> (2 : UInt64)) &&& m2)).toNat = pack 4 16 (bitSum x 4) := by
    have h := hstep 2 16 (by omega) (by omega) (by omega) (by omega) x1 m2 hx1 hm2
    exact h
  set x2 : UInt64 := (x1 &&& m2) + ((x1 >>> (2 : UInt64)) &&& m2)
  have hx3 : ((x2 &&& m4) + ((x2 >>> (4 : UInt64)) &&& m4)).toNat = pack 8 8 (bitSum x 8) := by
    have h := hstep 4 8 (by omega) (by omega) (by omega) (by omega) x2 m4 hx2 hm4
    exact h
  set x3 : UInt64 := (x2 &&& m4) + ((x2 >>> (4 : UInt64)) &&& m4)
  have hx4 : ((x3 &&& m8) + ((x3 >>> (8 : UInt64)) &&& m8)).toNat = pack 16 4 (bitSum x 16) := by
    have h := hstep 8 4 (by omega) (by omega) (by omega) (by omega) x3 m8 hx3 hm8
    exact h
  set x4 : UInt64 := (x3 &&& m8) + ((x3 >>> (8 : UInt64)) &&& m8)
  have hx5 : ((x4 &&& m16) + ((x4 >>> (16 : UInt64)) &&& m16)).toNat = pack 32 2 (bitSum x 32) := by
    have h := hstep 16 2 (by omega) (by omega) (by omega) (by omega) x4 m16 hx4 hm16
    exact h
  set x5 : UInt64 := (x4 &&& m16) + ((x4 >>> (16 : UInt64)) &&& m16)
  have hx6 : ((x5 &&& m32) + ((x5 >>> (32 : UInt64)) &&& m32)).toNat = pack 64 1 (bitSum x 64) := by
    have h := hstep 32 1 (by omega) (by omega) (by decide) (by decide) x5 m32 hx5 hm32
    exact h
  rw [hx6]
  simp [pack, bitSum]

lemma pairToNat_testBit (r : UInt64 × UInt64) (c : Nat) :
    (pairToNat r).testBit c = if c < 64 then r.1.toNat.testBit c else r.2.toNat.testBit (c - 64) := by
  unfold pairToNat
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq]
  have hlt : r.1.toNat < 2 ^ 64 := r.1.toBitVec.isLt
  have hor : r.1.toNat + (r.2.toNat <<< 64) = r.1.toNat ||| (r.2.toNat <<< 64) := by
    rw [Nat.or_comm, Nat.add_comm]
    exact Nat.shiftLeft_add_eq_or_of_lt hlt r.2.toNat
  rw [hor, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hc : c < 64
  · have hge : ¬(64 ≤ c) := by omega
    simp [hc, hge]
  · have hge : 64 ≤ c := by omega
    have hzero : r.1.toNat.testBit c = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))
    simp [hc, hge, hzero]

lemma pop128_eq_sum (r : UInt64 × UInt64) (m : Nat) (hm : m ≤ 128)
    (hhi : ∀ c, m ≤ c → c < 128 → (pairToNat r).testBit c = false) :
    pop128 r = ∑ c ∈ Finset.range m, if (pairToNat r).testBit c then 1 else 0 := by
  have h128 : pop128 r = ∑ c ∈ Finset.range 128, if (pairToNat r).testBit c then 1 else 0 := by
    unfold pop128
    rw [pop64_eq_sum, pop64_eq_sum, show (128 : Nat) = 64 + 64 by rfl, Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hlt : c < 64 := Finset.mem_range.1 hc
      rw [pairToNat_testBit]; simp [hlt]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hge : ¬(64 + c < 64) := by omega
      rw [pairToNat_testBit]; simp [hge]
  have hsplit : ∑ c ∈ Finset.range 128, (if (pairToNat r).testBit c then 1 else 0) =
      (∑ c ∈ Finset.range m, if (pairToNat r).testBit c then 1 else 0) +
      ∑ x ∈ Finset.range (128 - m), if (pairToNat r).testBit (m + x) then 1 else 0 := by
    rw [← Finset.sum_range_add]
    exact congrArg (fun n => ∑ c ∈ Finset.range n, if (pairToNat r).testBit c then 1 else 0) (by omega)
  have htail : (∑ x ∈ Finset.range (128 - m), if (pairToNat r).testBit (m + x) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hx' := Finset.mem_range.1 hx
      rw [hhi (m + x) (by omega) (by omega)]; rfl
  rw [h128, hsplit, htail, add_zero]

/-- Check that no bits >= m are set in `(lo, hi)`. -/
def maskHiOK (m : Nat) (r : UInt64 × UInt64) : Bool :=
  if m <= 64 then
    (r.2 == 0) && ((r.1 >>> m.toUInt64) == 0)
  else
    let rem := m - 64
    if rem >= 64 then true else (r.2 >>> rem.toUInt64) == 0

lemma maskHiOK_sound (m : Nat) (hm : m ≤ 128) (r : UInt64 × UInt64)
    (h : maskHiOK m r = true) (c : Nat) (hc1 : m ≤ c) (hc2 : c < 128) :
    (pairToNat r).testBit c = false := by
  rw [pairToNat_testBit]
  unfold maskHiOK at h
  by_cases hm64 : m ≤ 64
  · simp only [hm64, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hc64 : c < 64
    · simp only [hc64, ↓reduceIte]
      have hsr : (r.1 >>> m.toUInt64).toNat = 0 := by rw [h.2]; rfl
      have hm_nat : m.toUInt64.toNat = m := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hdiv : r.1.toNat >>> m = 0 := by
        have hm_lt : m < 64 := by omega
        rw [UInt64.toNat_shiftRight, hm_nat, Nat.mod_eq_of_lt hm_lt] at hsr
        exact hsr
      have ht := congrArg (fun n => n.testBit (c - m)) hdiv
      rw [Nat.testBit_shiftRight, Nat.zero_testBit] at ht
      rwa [Nat.add_sub_cancel' hc1] at ht
    · simp only [hc64, ↓reduceIte, h.1]; exact Nat.zero_testBit _
  · simp only [hm64, ↓reduceIte] at h
    have hc64 : ¬(c < 64) := by omega
    simp only [hc64, ↓reduceIte]
    by_cases hrem : m - 64 ≥ 64
    · omega
    · simp only [hrem, ↓reduceIte, beq_iff_eq] at h
      have hsr : (r.2 >>> (m - 64).toUInt64).toNat = 0 := by rw [h]; rfl
      have hr_nat : (m - 64).toUInt64.toNat = m - 64 := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hdiv : r.2.toNat >>> (m - 64) = 0 := by
        rw [UInt64.toNat_shiftRight, hr_nat, Nat.mod_eq_of_lt (by omega)] at hsr
        exact hsr
      have ht := congrArg (fun n => n.testBit ((c - 64) - (m - 64))) hdiv
      rw [Nat.testBit_shiftRight, Nat.zero_testBit] at ht
      rwa [Nat.add_sub_cancel' (by omega)] at ht

lemma xor_pairToNat (r q : UInt64 × UInt64) (c : Nat) :
    (pairToNat (r.1 ^^^ q.1, r.2 ^^^ q.2)).testBit c =
      ((pairToNat r).testBit c ^^ (pairToNat q).testBit c) := by
  rw [pairToNat_testBit, pairToNat_testBit, pairToNat_testBit]
  by_cases hc : c < 64
  · simp [hc, UInt64.toNat_xor, Nat.testBit_xor]
  · simp [hc, UInt64.toNat_xor, Nat.testBit_xor]

def matOfPairs (k : Nat) (rows : List (UInt64 × UInt64)) : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ :=
  Matrix.of fun i j => if (pairToNat (rows.getD i.val (0, 0))).testBit j.val then -1 else 1

lemma matOfPairs_pm1 (k : Nat) (rows : List (UInt64 × UInt64)) (i j : Fin (4 * k)) :
    matOfPairs k rows i j = 1 ∨ matOfPairs k rows i j = -1 := by
  simp only [matOfPairs, Matrix.of_apply]; split_ifs <;> simp

lemma gammaMatrixInt_pm1 (k : Nat) (N : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ)
    (hpm : ∀ i j, N i j = 1 ∨ N i j = -1) (x y : Unit ⊕ Fin (4 * k)) :
    gammaMatrixInt k N x y = 1 ∨ gammaMatrixInt k N x y = -1 := by
  rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
  · simp [gammaMatrixInt]
  · simp [gammaMatrixInt]
  · simp [gammaMatrixInt]
  · simp only [gammaMatrixInt, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    split_ifs
    · left; rfl
    · rcases hpm i j with h | h <;> simp [h]
    · exact hpm i j

def checkRowAgainst (half : Nat) (r : UInt64 × UInt64) : List (UInt64 × UInt64) → Bool
  | [] => true
  | q :: qs => (pop128 (r.1 ^^^ q.1, r.2 ^^^ q.2) == half) && checkRowAgainst half r qs

def checkListOrth (half : Nat) : List (UInt64 × UInt64) → Bool
  | [] => true
  | r :: rs => checkRowAgainst half r rs && checkListOrth half rs

def checkAllMasks (m : Nat) : List (UInt64 × UInt64) → Bool
  | [] => true
  | r :: rs => maskHiOK m r && checkAllMasks m rs

def sumPopList : List (UInt64 × UInt64) → Nat
  | [] => 0
  | r :: rs => pop128 r + sumPopList rs

def bitPair (r : UInt64 × UInt64) (c : Nat) : Bool :=
  if c < 64 then ((r.1 >>> c.toUInt64) &&& 1) == 1 else ((r.2 >>> (c - 64).toUInt64) &&& 1) == 1

lemma bitPair_eq_testBit (r : UInt64 × UInt64) (c : Nat) (hc : c < 128) :
    bitPair r c = (pairToNat r).testBit c := by
  unfold bitPair
  rw [pairToNat_testBit]
  by_cases h64 : c < 64
  · simp only [h64, ↓reduceIte]
    have hcn : c.toUInt64.toNat = c := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h1 : ((r.1 >>> c.toUInt64) &&& (1 : UInt64)).toNat = (r.1.toNat >>> c) &&& 1 := by
      change ((r.1 >>> c.toUInt64).toNat &&& 1) = _
      rw [UInt64.toNat_shiftRight, hcn, Nat.mod_eq_of_lt h64]
    have h2 : (r.1.toNat >>> c) &&& 1 = (r.1.toNat / 2 ^ c) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hbeq : (((r.1 >>> c.toUInt64) &&& (1 : UInt64)) == 1) =
        ((((r.1 >>> c.toUInt64) &&& (1 : UInt64)).toNat) == 1) := by
      by_cases heq : ((r.1 >>> c.toUInt64) &&& (1 : UInt64)) = 1
      · rw [heq]; rfl
      · have hne : ((r.1 >>> c.toUInt64) &&& (1 : UInt64)).toNat ≠ 1 := fun h => heq (UInt64.ext h)
        rw [beq_eq_false_iff_ne.2 heq, beq_eq_false_iff_ne.2 hne]
    rw [hbeq, h1, h2]
    have : (r.1.toNat / 2 ^ c) % 2 = 0 ∨ (r.1.toNat / 2 ^ c) % 2 = 1 := by omega
    rcases this with hv | hv <;> simp [hv]
  · simp only [h64, ↓reduceIte]
    have hcn : (c - 64).toUInt64.toNat = c - 64 := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h1 : ((r.2 >>> (c - 64).toUInt64) &&& (1 : UInt64)).toNat = (r.2.toNat >>> (c - 64)) &&& 1 := by
      change ((r.2 >>> (c - 64).toUInt64).toNat &&& 1) = _
      rw [UInt64.toNat_shiftRight, hcn, Nat.mod_eq_of_lt (by omega)]
    have h2 : (r.2.toNat >>> (c - 64)) &&& 1 = (r.2.toNat / 2 ^ (c - 64)) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hbeq : (((r.2 >>> (c - 64).toUInt64) &&& (1 : UInt64)) == 1) =
        ((((r.2 >>> (c - 64).toUInt64) &&& (1 : UInt64)).toNat) == 1) := by
      by_cases heq : ((r.2 >>> (c - 64).toUInt64) &&& (1 : UInt64)) = 1
      · rw [heq]; rfl
      · have hne : ((r.2 >>> (c - 64).toUInt64) &&& (1 : UInt64)).toNat ≠ 1 := fun h => heq (UInt64.ext h)
        rw [beq_eq_false_iff_ne.2 heq, beq_eq_false_iff_ne.2 hne]
    rw [hbeq, h1, h2]
    have : (r.2.toNat / 2 ^ (c - 64)) % 2 = 0 ∨ (r.2.toNat / 2 ^ (c - 64)) % 2 = 1 := by omega
    rcases this with hv | hv <;> simp [hv]

def checkFirst3 (k : Nat) (r0 r1 r2 : UInt64 × UInt64) : Nat → Bool
  | 0 => true
  | c + 1 =>
      let b0 := !(c < 2 * k)
      let b1 := !(c < k || (2 * k <= c && c < 3 * k))
      let b2 := !(c < k || 3 * k <= c)
      (bitPair r0 c == b0) && (bitPair r1 c == b1) && (bitPair r2 c == b2) &&
      checkFirst3 k r0 r1 r2 c

def checkWitness (k nu : Nat) (rows : List (UInt64 × UInt64)) : Bool :=
  match rows with
  | r0 :: r1 :: r2 :: rest =>
      let all := r0 :: r1 :: r2 :: rest
      (all.length == 4 * k) &&
      checkAllMasks (4 * k) all &&
      checkFirst3 k r0 r1 r2 (4 * k) &&
      checkListOrth (2 * k) all &&
      (2 * sumPopList all + nu == (4 * k) * (4 * k))
  | _ => false

lemma checkAllMasks_sound (m : Nat) (l : List (UInt64 × UInt64))
    (h : checkAllMasks m l = true) (i : Nat) (hi : i < l.length) :
    maskHiOK m (l.getD i (0, 0)) = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [checkAllMasks, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => exact ih h.2 i (by simpa using hi)

lemma checkRowAgainst_sound (half : Nat) (r : UInt64 × UInt64) (l : List (UInt64 × UInt64))
    (h : checkRowAgainst half r l = true) (j : Nat) (hj : j < l.length) :
    pop128 (r.1 ^^^ (l.getD j (0, 0)).1, r.2 ^^^ (l.getD j (0, 0)).2) = half := by
  induction l generalizing j with
  | nil => simp at hj
  | cons q qs ih =>
    simp only [checkRowAgainst, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j => exact ih h.2 j (by simpa using hj)

lemma checkListOrth_sound (half : Nat) (l : List (UInt64 × UInt64))
    (h : checkListOrth half l = true) (i j : Nat) (hij : i < j) (hj : j < l.length) :
    pop128 ((l.getD i (0, 0)).1 ^^^ (l.getD j (0, 0)).1,
            (l.getD i (0, 0)).2 ^^^ (l.getD j (0, 0)).2) = half := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons r rs ih =>
    simp only [checkListOrth, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => simpa using checkRowAgainst_sound half r rs h.1 j (by simpa using hj)
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih h.2 i j (by omega) (by simpa using hj)

lemma sumPopList_eq_sum (l : List (UInt64 × UInt64)) :
    sumPopList l = ∑ i ∈ Finset.range l.length, pop128 (l.getD i (0, 0)) := by
  induction l with
  | nil => simp [sumPopList]
  | cons r rs ih =>
    simp only [sumPopList, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih]
    omega

lemma checkFirst3_sound (k : Nat) (r0 r1 r2 : UInt64 × UInt64) (n : Nat)
    (h : checkFirst3 k r0 r1 r2 n = true) (c : Nat) (hc : c < n) :
    bitPair r0 c = !(c < 2 * k) ∧
    bitPair r1 c = !(c < k || (2 * k ≤ c && c < 3 * k)) ∧
    bitPair r2 c = !(c < k || 3 * k ≤ c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkFirst3, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : c = n
    · subst heq; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 (by omega)

/-- **Master End-to-End Soundness Theorem:**
    Connects the fast kernel `UInt64 × UInt64` witness checker directly to `orrick_solomon_int_abs_det`:
    proves `∃ X : Matrix (Fin (4k+1)) (Fin (4k+1)) ℤ` with `{±1}` entries and exact determinant
    `|X.det| = 2^(4k) * μ * k^(2k-1)` with ZERO external trust! -/
theorem exists_pm1_det_of_checkWitness {k nu : Nat} (hk : 0 < k) (hm128 : 4 * k ≤ 128)
    (rows : List (UInt64 × UInt64)) (hchk : checkWitness k nu rows = true)
    {μ : ℤ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ = 2 * (4 * k : ℤ) + (nu : ℤ)) :
    ∃ X : Matrix (Fin (4 * k + 1)) (Fin (4 * k + 1)) ℤ,
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      |X.det| = (2 : ℤ) ^ (4 * k) * μ * (k : ℤ) ^ (2 * k - 1) := by
  rcases rows with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, rest⟩⟩⟩
  · simp [checkWitness] at hchk
  · simp [checkWitness] at hchk
  · simp [checkWitness] at hchk
  · set all := r0 :: r1 :: r2 :: rest
    have hchk' :
        (((all.length == 4 * k) && checkAllMasks (4 * k) all &&
          checkFirst3 k r0 r1 r2 (4 * k) && checkListOrth (2 * k) all &&
          (2 * sumPopList all + nu == (4 * k) * (4 * k))) = true) := hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk'
    obtain ⟨⟨⟨⟨hlen, hmasks⟩, hf3⟩, horth⟩, hsum⟩ := hchk'
    let N := matOfPairs k all
    have hhi (i : Fin (4 * k)) (c : Nat) (hc1 : 4 * k ≤ c) (hc2 : c < 128) :
        (pairToNat (all.getD i.val (0, 0))).testBit c = false :=
      maskHiOK_sound (4 * k) hm128 _ (checkAllMasks_sound (4 * k) all hmasks i.val (by omega)) c hc1 hc2
    have hH : N * Nᵀ = (4 * k : ℤ) • 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        have hsq (c : Fin (4 * k)) : N i c * N i c = 1 := by
          rcases matOfPairs_pm1 k all i c with h | h <;> simp [N, h]
        simp_rw [hsq]; simp [Finset.sum_const, Fintype.card_fin]
      · simp only [hij, ↓reduceIte, mul_zero]
        let ri := all.getD i.val (0, 0)
        let rj := all.getD j.val (0, 0)
        let rx : UInt64 × UInt64 := (ri.1 ^^^ rj.1, ri.2 ^^^ rj.2)
        have hterm (c : Fin (4 * k)) :
            N i c * N j c = 1 - 2 * (if (pairToNat rx).testBit c.val then (1 : ℤ) else 0) := by
          simp only [N, matOfPairs, Matrix.of_apply, rx, ri, rj, xor_pairToNat]
          cases (pairToNat (all.getD i.val (0, 0))).testBit c.val <;>
            cases (pairToNat (all.getD j.val (0, 0))).testBit c.val <;> rfl
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        have hrx_hi (c : Nat) (hc1 : 4 * k ≤ c) (hc2 : c < 128) : (pairToNat rx).testBit c = false := by
          rw [xor_pairToNat, hhi i c hc1 hc2, hhi j c hc1 hc2]; rfl
        have hpop_sum : (∑ c : Fin (4 * k), if (pairToNat rx).testBit c.val then (1 : ℤ) else 0) =
            (pop128 rx : ℤ) := by
          rw [pop128_eq_sum rx (4 * k) hm128 hrx_hi, ← Fin.sum_univ_eq_sum_range]
          push_cast; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> rfl
        have hpop : pop128 rx = 2 * k := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact checkListOrth_sound (2 * k) all horth i.val j.val hlt (by omega)
          · have hcomm : rx = (rj.1 ^^^ ri.1, rj.2 ^^^ ri.2) := by
              simp only [rx, UInt64.xor_comm]
            rw [hcomm]
            exact checkListOrth_sound (2 * k) all horth j.val i.val hgt (by omega)
        rw [hpop_sum, hpop]; push_cast; ring
    have h3 : IsThreeNormalizedInt k N := by
      intro r hr c
      have hfc := checkFirst3_sound k r0 r1 r2 (4 * k) hf3 c.val c.isLt
      have hc128 : c.val < 128 := by omega
      rw [bitPair_eq_testBit r0 c.val hc128, bitPair_eq_testBit r1 c.val hc128,
        bitPair_eq_testBit r2 c.val hc128] at hfc
      simp only [N, matOfPairs, Matrix.of_apply]
      rcases r with ⟨rv, hrv⟩
      interval_cases rv
      · simp only [all, List.getD_cons_zero, hfc.1, canonEntryInt]
        by_cases h : c.val < 2 * k <;> simp [h]
      · simp only [all, List.getD_cons_succ, List.getD_cons_zero, hfc.2.1, canonEntryInt]
        by_cases h : c.val < k ∨ (2 * k ≤ c.val ∧ c.val < 3 * k) <;> simp [h] <;> omega
      · simp only [all, List.getD_cons_succ, List.getD_cons_zero, hfc.2.2, canonEntryInt]
        by_cases h : c.val < k ∨ 3 * k ≤ c.val <;> simp [h] <;> omega
    have hex : excessInt N = (nu : ℤ) := by
      unfold excessInt
      have hrow (i : Fin (4 * k)) :
          ∑ c : Fin (4 * k), N i c = (4 * k : ℤ) - 2 * (pop128 (all.getD i.val (0, 0)) : ℤ) := by
        have ht (c : Fin (4 * k)) :
            N i c = 1 - 2 * (if (pairToNat (all.getD i.val (0, 0))).testBit c.val then (1 : ℤ) else 0) := by
          simp only [N, matOfPairs, Matrix.of_apply]
          cases (pairToNat (all.getD i.val (0, 0))).testBit c.val <;> rfl
        simp_rw [ht]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        congr 2
        rw [pop128_eq_sum _ (4 * k) hm128 (hhi i), ← Fin.sum_univ_eq_sum_range]
        push_cast; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> rfl
      simp_rw [hrow]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hsp : ∑ x : Fin (4 * k), (pop128 (all.getD x.val (0, 0)) : ℤ) = (sumPopList all : ℤ) := by
        rw [sumPopList_eq_sum, hlen, ← Fin.sum_univ_eq_sum_range]; push_cast; rfl
      rw [hsp]
      have hsum_z : 2 * (sumPopList all : ℤ) + (nu : ℤ) = (4 * k : ℤ) * (4 * k : ℤ) := by
        exact_mod_cast hsum
      push_cast; linarith
    have hdet := orrick_solomon_int_abs_det hk N hH h3 hμ0 (by rw [hex]; exact hμ)
    let e : Unit ⊕ Fin (4 * k) ≃ Fin (4 * k + 1) :=
      { toFun := fun x => match x with
          | Sum.inl () => ⟨0, by omega⟩
          | Sum.inr i => ⟨i.val + 1, by omega⟩
        invFun := fun y => if hy : y.val = 0 then Sum.inl () else Sum.inr ⟨y.val - 1, by omega⟩
        left_inv := fun x => by rcases x with ⟨⟩ | ⟨i, hi⟩ <;> simp
        right_inv := fun ⟨y, hy⟩ => by
          by_cases h0 : y = 0
          · simp [h0]
          · simp [h0]; omega }
    let X : Matrix (Fin (4 * k + 1)) (Fin (4 * k + 1)) ℤ :=
      (gammaMatrixInt k N).submatrix e.symm e.symm
    refine ⟨X, fun i j => gammaMatrixInt_pm1 k N (matOfPairs_pm1 k all) (e.symm i) (e.symm j), ?_⟩
    have hre : X.det = (gammaMatrixInt k N).det := Matrix.det_reindex_self e (gammaMatrixInt k N)
    rw [hre, hdet]

def W_80 : List (UInt64 × UInt64) := [(18446742974197923840, 65535), (17293823668613283840, 65535), (1152921504605798400, 0), (4190944016791163604, 35538), (10596376578408187423, 53390), (10559626714668001570, 52353), (14145936483652321814, 26914), (11648051473461231683, 5203), (613312130941686920, 19983), (12188110326190254900, 23132), (13066264587302776288, 33945), (16397483845959911124, 8506), (4949633613525293400, 4330), (1327298861480620652, 46409), (136254890748982456, 27532), (12159945640367382643, 12752), (12023241270553422644, 23132), (11165655978863713317, 24937), (14713051282838681361, 50378), (4274287485171067033, 21786), (10553496236343442514, 3910), (12239105485888895623, 35207), (18375015629542789555, 11300), (17834473609811816900, 16907), (6819604847449449743, 6231), (375788224169724515, 28302), (12399478902244875944, 13522), (11263707819189043797, 34445), (14594926492482447713, 9006), (6423502217569315636, 42403), (11501076373734444156, 47619), (14503608141520004936, 8096), (3046337665735905638, 39086), (9467163229621585325, 49906), (3802495120555416353, 54050), (7070105981019729941, 30337), (8760933477521471040, 61508), (15038024584325915275, 43544), (11018346443806671864, 17463), (14857979295034124492, 57748), (4407232412960505094, 27026), (7778420533196887602, 52273), (14721582621636012170, 55393), (7307455839982681153, 33341), (8567610131086355037, 3252), (2323125963227365737, 43287), (8682245295678668846, 17080), (15085182037169214693, 6372), (7946660398721344571, 34634), (4076627666976116495, 8937), (15649487972885109427, 4889), (8073541664246353528, 18757), (4793289145980898468, 40344), (1467625720812038032, 14395), (728671682896661971, 63028), (11761183631888472344, 44136), (6717827526215647653, 7500), (17590595812210251118, 18192), (4843738579524168418, 21219), (1577183833054478806, 63296), (9685159256250570497, 29077), (3408174043873805258, 11209), (7464022460356182969, 49605), (3552964234529106061, 25702), (3654935481002305409, 8096), (7233857082624707765, 47619), (15224103610157210377, 43600), (8818677718217478082, 61452), (1591558504023012002, 33150), (4669521166700648854, 9437), (583132722227081685, 52081), (11615743470905894174, 37165), (4744691141549674246, 34646), (1658351264323724338, 8949), (11972140739756972686, 5925), (1081228577151290949, 19833), (2128604934725130264, 37812), (5427242365116511020, 13847), (398776309248963183, 64568), (12442427395385386660, 42596)]
private lemma w80_ok : checkWitness 20 656 W_80 = true := by decide
theorem exists_record_n81 : ∃ X : Matrix (Fin 81) (Fin 81) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 80 * 204 * 20 ^ 39 := by
  have h := exists_pm1_det_of_checkWitness (k := 20) (nu := 656) (by omega) (by omega) W_80 w80_ok (μ := 204) (by omega) (by omega)
  rw [show 4 * 20 + 1 = 81 by rfl, show 4 * 20 = 80 by rfl, show 2 * 20 - 1 = 39 by rfl,
      show ((20 : ℕ) : ℤ) = 20 by rfl] at h
  exact h

def W_88 : List (UInt64 × UInt64) := [(18446726481523507200, 16777215), (17592181850112, 16777212), (18446744073705357312, 3), (12539816463303184271, 4887101), (13709173107298875969, 4524952), (3292230848867147014, 1895106), (8957714135251593633, 3093766), (10531370012835718076, 12331208), (15927197825073104954, 9058666), (12961740275074990973, 2537136), (11716891818311886182, 15814702), (2048535523901680804, 11760176), (960332113944589251, 16490626), (13589050695639401681, 12614736), (11937405233246216461, 6366568), (8415445447407374991, 9227812), (1079217114915691416, 1177652), (4681142222613682600, 6915553), (15218532068243385497, 14475780), (14567177290252687445, 10032279), (12989884503376090393, 8064050), (11554399828335323445, 13156598), (12817820859486232099, 2453679), (3066790975854504466, 15639808), (4926729169662371361, 173789), (2749059762839402770, 9570231), (10190138534340497787, 16171601), (8757562850082565096, 13738269), (16552137467483545380, 12028176), (5724296443060309654, 7349372), (14468617959886174032, 489028), (2502273569431717771, 10425433), (16774313132069605516, 11572176), (8274300549463267920, 15876712), (8677326379597039543, 8016707), (2617493329553154638, 1864051), (2982970038697446664, 9245260), (8170449623743342036, 1085294), (13867548202997991546, 5740042), (190265849615420961, 2283862), (5378825389945229795, 4467574), (1458703286443591273, 13962021), (1668721179989038784, 13210850), (14863598713910363758, 11373638), (11388208745601428384, 3447523), (4256081336144462444, 1287795), (1398984257934487970, 740888), (8656881152452228142, 12806353), (5730955443750102047, 3605412), (14500619564837561093, 8834106), (2866968521255732592, 6170821), (9876809761677939353, 3361103), (4243658247858905659, 9553350), (1852958874355867738, 2758836), (1735782536419824917, 1357193), (6314681540411769621, 13366019), (7218022495091853835, 7368330), (10730980482083391646, 4694239), (8145579000158853684, 8133653), (10545645630422519059, 10595169), (8806865440255786057, 3064041), (14086155339576980003, 6041968), (9335091518317284585, 1599378), (7065112454746980818, 2484251), (7427753692573869240, 6673042), (10503634154971379202, 12100127), (6289112147949422919, 9785816), (15316852774964494754, 9847973), (4738549969274351253, 13043955), (10295292766341672036, 5950729), (15763596852948027272, 6177210), (15176326353225039630, 5455554), (15492831587687167242, 6346069), (16438616813794793202, 8565160), (11705075426120888460, 12991239), (1490025498239856837, 7770190), (974273808307600184, 12867179), (16250844777831360707, 1808993), (238411139371965644, 10904867), (851487507837763751, 14687881), (4969767444245456728, 11017115), (14422131900722135876, 6906533), (1251111813274438478, 4381060), (6238222931007134061, 11149918), (10714564492223638230, 2967377), (1773169458418193462, 5079866), (5099708387718508605, 1701929), (12042358333147517620, 738252)]
private lemma w88_ok : checkWitness 22 728 W_88 = true := by decide
theorem exists_record_n89 : ∃ X : Matrix (Fin 89) (Fin 89) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 88 * 226 * 22 ^ 43 := by
  have h := exists_pm1_det_of_checkWitness (k := 22) (nu := 728) (by omega) (by omega) W_88 w88_ok (μ := 226) (by omega) (by omega)
  rw [show 4 * 22 + 1 = 89 by rfl, show 4 * 22 = 88 by rfl, show 2 * 22 - 1 = 43 by rfl,
      show ((22 : ℕ) : ℤ) = 22 by rfl] at h
  exact h

def W_92 : List (UInt64 × UInt64) := [(18446673704965373952, 268435455), (70368735789056, 268435424), (18446744073701163008, 31), (4365818266085039282, 117890196), (7333582913606898946, 155797923), (8651231728539540970, 40797865), (5219122645326070356, 19313491), (15591733235256531378, 10209998), (12139833854168671271, 142528773), (7514928981561683585, 171003445), (17388453635370821577, 100852220), (11260276023653200646, 202664629), (3733912109630272797, 4062217), (1992884214179104158, 200802388), (7017947602765988387, 117213208), (11188831118807841382, 12465361), (1654542761699649065, 11701928), (9359396978009831466, 193115917), (11299047849553222857, 81482056), (6078595869339570541, 162728720), (10776240901961582376, 151696930), (17407218693038383270, 91377760), (18251144538864838795, 60173634), (14152857654231379764, 118167757), (8134961670853619928, 139901031), (947710132094937432, 56249617), (3059369617474782154, 93935107), (11592478527195192910, 14781814), (15290337094104991043, 23180505), (6274455559462165252, 44862822), (14313500614243428291, 39598980), (2774694741736117892, 18532189), (14989465766796268345, 72113499), (18122771294761928805, 29384421), (1255064271714611601, 98834093), (3051970132990911838, 100834787), (16596024466503846938, 13578800), (1124780992896284995, 74685006), (9639308655143423189, 115639171), (3011637218994427763, 159705672), (17233061006249138253, 135191224), (10007095175809896869, 51459514), (3501633351270062609, 127574167), (3248317599042563492, 29735709), (10635349501467505242, 180378513), (7711195556670900763, 93426089), (3473873025277508865, 181539707), (4851873280557638768, 210437844), (12758566669329967495, 201959248), (723836083037393962, 72623102), (13987164689909049610, 154453390), (4503717052958056552, 103621453), (6287708087847227606, 206810381), (2611365682237198534, 44072152), (11388778328690705171, 48488485), (7398552409441055023, 126298209), (5378932474762587076, 214098984), (1386933785760124592, 1407328), (11111039062627269825, 227387443), (6796323044941534855, 256251394), (14454072399635705981, 56460340), (12065751997807360864, 122995266), (5419108275054845609, 157428165), (12480059893275448220, 212734252), (17010804609246606008, 182543947), (2087688189621946925, 205899201), (8262420122159980980, 13091730), (13548341516339225716, 229640618), (11609393213565240029, 22490766), (325336022137973331, 153571454), (3919831781894040607, 164390094), (8696654454004435315, 203964166), (13960053768642272278, 236258921), (3829826695717339887, 169448167), (12007544957154019737, 204869329), (10601909334920447210, 254265371), (2542129021929593133, 241397910), (6710884858421410844, 36827778), (8272151061743434432, 187502984), (5028281734510808552, 78935095), (9860538179065446792, 176527556), (1187708418861467724, 122186284), (376521852484563171, 9389479), (1101298289148584113, 172530810), (9427761461646674103, 36334379), (12829271412523519844, 181869583), (13983388566444110989, 94952007), (4943598128940329646, 215529627), (11986826787998505456, 158900449), (16586360844296066161, 244380932), (5301512766106191173, 178151627), (12225904323443193344, 74132610)]
private lemma w92_ok : checkWitness 23 788 W_92 = true := by decide
theorem exists_record_n93 : ∃ X : Matrix (Fin 93) (Fin 93) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 92 * 243 * 23 ^ 45 := by
  have h := exists_pm1_det_of_checkWitness (k := 23) (nu := 788) (by omega) (by omega) W_92 w92_ok (μ := 243) (by omega) (by omega)
  rw [show 4 * 23 + 1 = 93 by rfl, show 4 * 23 = 92 by rfl, show 2 * 23 - 1 = 45 by rfl,
      show ((23 : ℕ) : ℤ) = 23 by rfl] at h
  exact h

def W_96 : List (UInt64 × UInt64) := [(18446462598732840960, 4294967295), (281474959933440, 4294967040), (18446744073692774400, 255), (11589355957067274840, 375298093), (8512968311688190168, 900546930), (11821413337385970212, 485175482), (2829778687488058288, 1855291927), (12819301220687003392, 131157832), (11351492685548705456, 1170531630), (9457263041663931657, 1690071201), (16775951680550332065, 2527619756), (14585579019860373025, 970138661), (7041152011403694738, 3667013912), (6418710603616368835, 213624934), (4854326125779276736, 2731080779), (3648622602740722051, 2457256349), (6343256677707006308, 1442953201), (11331948736120764806, 3551281699), (7694528472167035782, 388830565), (3911021411739093129, 2306932277), (12326376759431978508, 829725395), (17490091365625720000, 2769924867), (8767432316790913612, 3437319297), (2938215063531234386, 2101622983), (3793091729614934857, 3030723214), (9479058806334457879, 3307220828), (2697755384303503713, 2388931943), (5442334624582160104, 1479419659), (9410767511162747236, 2642830041), (802177450738037291, 2430081907), (16818865159870773616, 4102719828), (13705370030223433620, 2014067972), (7644132854643117330, 3237170374), (16158223441830543541, 2855013984), (1742360044120941976, 884639325), (5511473684503636938, 2232823563), (11282707581402150281, 3993179077), (1178584558453545018, 1007704040), (7298622279150826892, 732051866), (13290104916710805189, 48681792), (2783660463083005156, 1639079021), (5220051368887583261, 864149901), (10768219207850333766, 2892662301), (881877060240809890, 2232809652), (7357433758018106962, 1717652281), (3511248611365904558, 4031089706), (2598385509215598147, 3382478313), (980097463329696721, 583474928), (15388487891132116760, 3140528224), (138568452296582476, 438095286), (18195882123177624171, 656036882), (6256012849044795224, 3637007924), (15150699256373982284, 3256302190), (9758322990239924934, 4036170660), (17654167307034889589, 2425462155), (5013386191461663756, 2244968820), (14160858366385771462, 812836582), (10279804932393977155, 1586026570), (14150949835470800058, 214322115), (3707228535439706054, 487288016), (10112707283400942851, 2976453914), (2871863970750831777, 1444644482), (3038575048148649821, 3343032882), (9189604505572675843, 943909665), (1239727520566295777, 1933734270), (12232820085050611056, 2687984945), (3808100822736406830, 1675239489), (4676197006711070177, 1768524473), (6785355645917057392, 2340294796), (9669409041561627416, 1110173163), (15209936085523662295, 534052905), (2260088948135010416, 287824392), (1371082272078066229, 2802470023), (1933272558970948357, 1823869242), (14995757036359623588, 1282464023), (11027600982681110730, 1657613469), (11787710329656451578, 32027524), (14024977856516135714, 730175070), (13290123212790558802, 1269868210), (7859536328385145413, 1763492812), (1144340394853560477, 208778312), (10577053719714177745, 2824692178), (14288538690626853065, 1466961300), (6297608305814908450, 4133789888), (783205197060086894, 2862727430), (10210322026785751784, 3677440081), (6824279274899272740, 47984528), (5825631033166829201, 3517355219), (14188113679978985495, 1074788369), (3174145102739086484, 2589549151), (1272715152733031954, 187374503), (13422067439473955752, 3377170920), (8162775820986500907, 1077768796), (16933910169850195082, 2919683256), (16230292884773007625, 1497843206), (5324047342183500180, 3847770794)]
private lemma w96_ok : checkWitness 24 864 W_96 = true := by decide
theorem exists_record_n97 : ∃ X : Matrix (Fin 97) (Fin 97) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 96 * 264 * 24 ^ 47 := by
  have h := exists_pm1_det_of_checkWitness (k := 24) (nu := 864) (by omega) (by omega) W_96 w96_ok (μ := 264) (by omega) (by omega)
  rw [show 4 * 24 + 1 = 97 by rfl, show 4 * 24 = 96 by rfl, show 2 * 24 - 1 = 47 by rfl,
      show ((24 : ℕ) : ℤ) = 24 by rfl] at h
  exact h

def W_104 : List (UInt64 × UInt64) := [(18442240474082181120, 1099511627775), (4503599560261632, 1099511611392), (18446744073642442752, 16383), (3371982615626278569, 366316777936), (2410422088474310846, 904136176306), (7115505056253610882, 624054748815), (8983095555929204822, 323299427170), (603307258038893059, 884067285611), (10535435530725574248, 131242694259), (2639885256992617216, 278084648600), (8215045967894979024, 790368598556), (5424190842655280655, 242617591634), (17011064119740700318, 101545826068), (12224773423707665410, 430428594483), (14015234437911958586, 953718942237), (10599177823670612424, 65244852040), (13864903537544705347, 568853845781), (702689560538618436, 75220585333), (668929071632728139, 631654560847), (5554109779534036308, 370852678362), (8110290259860767893, 31603567417), (6175192981822546619, 567733224545), (15619419855835797273, 731622878370), (9639283202615480161, 870335812520), (1221976522855920685, 898955741130), (6786261299276127526, 912832458017), (13337785101718528163, 387005324672), (8706622140248545122, 181645054849), (11350411284476330478, 983992525764), (11590873084147908926, 262281154779), (1940245546358804895, 314177146134), (16586234924132151407, 700489598648), (6979555061006147272, 711005961362), (3287904854081667931, 166592795915), (13207615378842532370, 1009465721115), (9417798886647333207, 866684386881), (12204618880689247733, 37841388668), (4515219436803531853, 791894530160), (1252685834832477336, 257870788456), (17366319817494524453, 76786097923), (9707440107402744517, 517981045023), (1591746956993252355, 170728322348), (7823464657539700969, 616667123538), (9973335194784432884, 637736678154), (10347049334040712850, 76108105832), (10120974422262867328, 907852489937), (5453320497785182369, 541714338501), (5490778849950664888, 518907104649), (17609855860472372419, 362084173902), (343369144826660534, 44843526823), (16505451853392661261, 211238857409), (12550636317927053625, 226876766754), (3120505640032231828, 577894780833), (14115689666725817076, 444045270026), (3744897621683649324, 136835178757), (3770736180049873015, 86813353133), (10119903242291047301, 713181407510), (7747717969774178730, 553991671918), (547591519746489283, 808857372596), (5647951060534568136, 41269346983), (14594171520961887885, 339401421997), (2951144003143951118, 532590448172), (2773143130428183129, 43614366152), (13746734587358117132, 664438588427), (12187277996967943473, 743133367495), (9040177160852034065, 881427026436), (1682685753568237024, 416825366563), (7369536233116234360, 1045119946085), (4695057835032864611, 384746745274), (15187096842424961358, 294567647680), (2631276025570634918, 728711347534), (16161443524107866148, 467759859196), (2464115442063642413, 834194725237), (2829160706922695016, 332479637046), (16568535244796765794, 680776067140), (6559014048752190009, 826830348702), (4622470746891907541, 256239219175), (12830814814588151317, 985980388070), (4261061902196592356, 607512300697), (16992690160207773893, 1042716582944), (13266611697328679147, 321737419287), (1560797287022286868, 596409611476), (6673998474942370676, 949755196466), (14120129407205238811, 59736508592), (14706946857987467340, 602073682347), (15297628016142003096, 278413120597), (5157030115450368293, 26899636315), (5366550828068785458, 702827070296), (8603277597261137287, 135665094802), (17442583649049058178, 654499930594), (7716292399732403798, 447154517073), (4044522007246083018, 446211072249), (8212862442101824717, 965029454345), (12301216533371518064, 5735559556), (511376269483889678, 422635708038), (1269629922492425304, 776925874583), (11439507481033357427, 213366695569), (11035995576787835470, 632621684924), (4218618209613492049, 372225148622), (10424892170520677024, 146386863730), (16265142947479260504, 357466285350), (15941135720040834860, 179436036620), (6400431030305368353, 220084328508), (11926731224069213593, 933170336569)]
private lemma w104_ok : checkWitness 26 952 W_104 = true := by decide
theorem exists_record_n105 : ∃ X : Matrix (Fin 105) (Fin 105) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 104 * 290 * 26 ^ 51 := by
  have h := exists_pm1_det_of_checkWitness (k := 26) (nu := 952) (by omega) (by omega) W_104 w104_ok (μ := 290) (by omega) (by omega)
  rw [show 4 * 26 + 1 = 105 by rfl, show 4 * 26 = 104 by rfl, show 2 * 26 - 1 = 51 by rfl,
      show ((26 : ℕ) : ℤ) = 26 by rfl] at h
  exact h

def W_108 : List (UInt64 × UInt64) := [(18428729675200069632, 17592186044415), (18014398375264256, 17592185913344), (18446744073575333888, 131071), (2308926393431399119, 3869244549113), (1380470565561093409, 151321246160), (1032118624033362198, 7344694602044), (141245498351293993, 10550882546027), (11178431709146556054, 3585310954817), (2109231179531993427, 12854982829197), (14593594103523955810, 15899974636976), (11697315085743825195, 2381396248278), (1854550741042278166, 10422319266460), (5180264509320868732, 1734702565532), (11943726500712761734, 13097508285538), (8333473863802505753, 15991514764738), (1615053184414843622, 5476289442578), (8976670518907643097, 6953667551322), (11433259615583164429, 6295686170149), (10186697066195688074, 4893097690817), (937502663567754286, 4505326933326), (475470207313888729, 14030865252180), (2981718467307460211, 11269205713528), (16824260741491976472, 9408843613494), (6786514593299401061, 2516474896748), (5851343655734653018, 6370651828068), (5158504517823968421, 1830357357153), (334757411819981620, 5653626023738), (1248778866791785320, 6792602295912), (12791518970741786810, 6006923887389), (13473835576008833189, 14108169361496), (13192826051503772320, 9182148469526), (17337088515943928583, 5555727745414), (4655869109394755043, 12478591913269), (9695576623155376659, 11622981619530), (10408057552055981276, 3197251248010), (6942386522999481348, 3962578335253), (5390888743013028744, 10874456850682), (10966960673846530961, 7768467942483), (12378544363326800383, 13504135995938), (13013193702283089224, 2840681222968), (14484988149539510385, 7812078393778), (11969277343882833720, 16646372662057), (16657300481696764404, 12293582834243), (18172622128371803975, 10339866916106), (766505242968433025, 4385212996439), (3439045086927559746, 5640344048762), (3623049756366380116, 16088445006359), (9105228040225492543, 2961429514499), (7413618373876886082, 6978150210217), (4073334099339887196, 10223016559449), (5768924910622112142, 13647619480698), (9424772801431014989, 14544013536716), (3177600596238711473, 1083574236396), (14155840693325761680, 9280176842656), (11855154456475427424, 308330003495), (12334836278296732229, 3172078306360), (10728139937914351679, 9969334165040), (5333571929470630800, 13333404807695), (11368025658330557922, 17045848772692), (9923143914796467948, 693094590647), (6722067551502086665, 15807511005493), (8310155012870179635, 1925554329136), (16151345485274352782, 7156006856829), (1659609750806938642, 10741281753323), (2941725902690285622, 2514652084673), (7299235681321283396, 6392480334802), (2048909998616704424, 3584460506030), (14060335741403347147, 9369981137676), (14618148353115719250, 8837253712460), (16298827020481249660, 5985604785357), (2658954343407853987, 13760924312969), (6483267720360134820, 11026469359369), (977934490805374765, 16278533494287), (3996122640478756289, 4529736322059), (14344985793381723786, 3424567420954), (15179489876964980530, 7526187803695), (7514364105607418084, 9974318472206), (15552456051464460303, 3738626453516), (18225206722876269624, 6237973618752), (12757238751684043017, 9037776976025), (2593654635503927771, 3781121446191), (7746815073813273912, 1050371648768), (13403213351104335521, 1972275317420), (3871420785764621008, 16535747129508), (8971637873610904522, 732671154561), (5876005826426398960, 2977238157006), (3331684114375574202, 17064861555860), (2830065519323067541, 5828365651356), (11247424257769212247, 647954045670), (788362533942880329, 7991920814722), (5741256984181359502, 2323072169616), (10253664145300138456, 1233503678817), (11940522307121593156, 12026720799044), (1358402178644605538, 1265491649879), (4216668256464321804, 12176658572962), (1376739710781988974, 14114076747939), (9351789796636796565, 6758950195622), (14238347225482219829, 6887417193177), (9290650881151474962, 890278105243), (14713309885356337251, 15015237551003), (3112482889634772230, 13285518099429), (14505956073576355649, 6344512028161), (10835848063512289128, 11322015630549), (8134148919111862147, 4631730899556), (7219060417189286955, 12526486633158), (6238966740102554837, 8988736455857), (4927137669874240029, 9169879142519), (15156636992940032932, 17128567615976)]
private lemma w108_ok : checkWitness 27 1044 W_108 = true := by decide
theorem exists_record_n109 : ∃ X : Matrix (Fin 109) (Fin 109) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 108 * 315 * 27 ^ 53 := by
  have h := exists_pm1_det_of_checkWitness (k := 27) (nu := 1044) (by omega) (by omega) W_108 w108_ok (μ := 315) (by omega) (by omega)
  rw [show 4 * 27 + 1 = 109 by rfl, show 4 * 27 = 108 by rfl, show 2 * 27 - 1 = 53 by rfl,
      show ((27 : ℕ) : ℤ) = 27 by rfl] at h
  exact h

def W_116 : List (UInt64 × UInt64) := [(18158513697557839872, 4503599627370495), (288230375614840832, 4503599618981888), (18446744073172680704, 8388607), (1696986884839163441, 4363354744942919), (9564064410124049426, 394384134513258), (16021754180951651811, 1761479345465602), (3758740326963209289, 4248759461102654), (17122425792378242365, 1218927585940362), (12327959814886742370, 3137066453609129), (6452833199334931978, 4082716692986984), (16565759917432099034, 618427102347014), (16789609590032904388, 4034737465198799), (9884236541952511494, 1146444124858865), (5962288830724796866, 237709205692653), (3635185158156561506, 2417858871346662), (633091806565525717, 145630500546974), (7141168959126160059, 4018445464285862), (9631197535935310264, 2306013472907373), (8179571461244596103, 1175831734552388), (3813480692111413672, 1283696222545586), (5443239691108847688, 4059260576907676), (11535826561105310377, 1603610131098501), (9369231392505391284, 1806714549785072), (17570513453671162641, 1074398603864760), (18177199865268013996, 3184337947295809), (5509312719147124320, 3534345832891365), (5851694417414242895, 418378299894090), (10512669593201816711, 3258751981691843), (6208242483595385623, 2857567527717537), (2216473068695921686, 1122915189008950), (7368682143101904075, 2573113859848364), (2725022817892643194, 2501024129991889), (15087439412407115466, 1585060678652570), (14561625759488866354, 846466807235863), (2453655371725343562, 2419521948033799), (7374906290872069145, 494738800254912), (4719251295000800944, 1870394996803595), (6968353606090350863, 529570372030835), (4382430616369587828, 45994212929673), (15018673417164096745, 2080572850939248), (295344707628663815, 1982448124945049), (12577789835002414544, 1327116623517760), (11161928347415696559, 3450194076022948), (1911745524941599323, 579022621233088), (12759690179658993937, 1656272574030924), (15289031464257480972, 100519801838212), (7510714727968305985, 1853667352189042), (2434697553463365804, 2620258214693738), (5527845581538308206, 3449553373720128), (13548938243615056043, 3254279725019225), (8612099812865333126, 798649505940700), (13466760487827926272, 4205151168127874), (8787098160308060375, 3283204305344801), (2462159036201306355, 2939116270958552), (6285382284993782698, 3634255875878811), (6795655601533077977, 338501943051491), (10128116436486005567, 4398621072166894), (16664669413796378328, 1874286034576112), (11914927695959405252, 591525052593955), (3500519300299828096, 3661470052522804), (9561712207541108040, 3144927727426514), (8512771822023390748, 3714443339794571), (14186863334356763570, 2071560071187873), (2100022965389912273, 3591597424418329), (10318170740598579851, 621511679100468), (12411648185989674646, 2513648420451334), (4156902015105076664, 577162858146204), (14808465796987670080, 2745267485140512), (666790080467206503, 1322026049803946), (18003205576205498395, 3441819038220592), (13983694354659005621, 2419101063876186), (11121701148614099906, 361556853166668), (5226909884835092114, 2802679183267733), (10861728784934998753, 2733292029155720), (4190622774779211900, 2203612979078913), (15029602770359521017, 2497746901413425), (9791408633591119899, 1294842667371789), (15242809318730512421, 189435566634211), (7414382141784562261, 4056146545881965), (7099556686526760098, 1188354740017747), (17325035536558986514, 2820147178919193), (13491870703562529918, 1680410451008053), (3273034534033602099, 379985010985204), (8402475846358932734, 2130725818712940), (1172675169035737132, 761507279920684), (11576109982106827473, 1491781100586159), (7144710158662632820, 2537477896383542), (15104079644207178841, 2910471881069223), (2239589127690912412, 2309784255390066), (12333782004180277133, 2684015793231264), (13880287385300501374, 988724568420502), (9250025646970963532, 811752997129725), (13138665910793722398, 3594637526794682), (380286392617710883, 2344671245128505), (1757201183705371417, 1237200947884631), (15236083822141349940, 3673081063888580), (11811066373751498605, 3066352750611029), (10849566352460092869, 3485130594274615), (5703229846306766241, 1102451673498414), (16455256874655205639, 4131518297926660), (18423841320748704356, 324576483772184), (3436567905648478346, 2186345997196515), (546810773477924173, 2001200340972689), (12864971740212405802, 680303781977131), (14912425662931933737, 2984165705322590), (1828350415426082200, 3141452710547143), (1514283642999493488, 784234576271650), (5137351709400348812, 499735140972821), (7551625420310256161, 2665660761697426), (13243407943176116835, 1415263092230743), (1576053325729917670, 4345991967741078), (214378628327240596, 4242787766697592), (3095200621809782413, 637044710655499), (9458710922773344090, 3764041428860234), (3832627255654637089, 689951742393796), (5390890966653368104, 1468433585730861)]
private lemma w116_ok : checkWitness 29 1108 W_116 = true := by decide
theorem exists_record_n117 : ∃ X : Matrix (Fin 117) (Fin 117) ℤ,
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ |X.det| = 2 ^ 116 * 335 * 29 ^ 57 := by
  have h := exists_pm1_det_of_checkWitness (k := 29) (nu := 1108) (by omega) (by omega) W_116 w116_ok (μ := 335) (by omega) (by omega)
  rw [show 4 * 29 + 1 = 117 by rfl, show 4 * 29 = 116 by rfl, show 2 * 29 - 1 = 57 by rfl,
      show ((29 : ℕ) : ℤ) = 29 by rfl] at h
  exact h

end EndToEndBitCertificate
end OverInt
end OrrickSolomon
