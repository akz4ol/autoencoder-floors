import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Five linear features determine a 3D rotation -/
open Matrix

namespace Latent

/-- Real-arithmetic core. `(a,b,c,d)` parametrises the kernel of the five features on `3 × 3`
matrices, `s` is the double eigenvalue of `Dᵀ D`. -/
theorem kernel_core {a b c d s : ℝ}
    (htr : (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2 + c ^ 2) + ((a - b) ^ 2 + a ^ 2 + d ^ 2) = 2 * s)
    (h12 : (s - (a ^ 2 + b ^ 2)) * (s - (a ^ 2 + b ^ 2 + c ^ 2)) = 0)
    (h13 : (s - (a ^ 2 + b ^ 2)) * (s - ((a - b) ^ 2 + a ^ 2 + d ^ 2)) = (a ^ 2) ^ 2)
    (h23 : (s - (a ^ 2 + b ^ 2 + c ^ 2)) * (s - ((a - b) ^ 2 + a ^ 2 + d ^ 2))
      = (a ^ 2 - b * (a - b) + c * d) ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have z : ∀ {x : ℝ}, x ^ 2 ≤ 0 → x = 0 := fun h => pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))
  have pa := sq_nonneg a; have pb := sq_nonneg b; have pc := sq_nonneg c
  have pd := sq_nonneg d; have pab := sq_nonneg (a - b)
  rcases mul_eq_zero.1 h12 with h | h
  · rw [h, zero_mul] at h13
    have ha : a = 0 := by
      have : a ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h13.symm
      exact z this.le
    subst ha
    have e : (0 - b) ^ 2 = b ^ 2 := by ring
    rw [e] at htr
    exact ⟨rfl, z (by linarith), z (by linarith), z (by linarith)⟩
  · have hs : s = a ^ 2 + b ^ 2 + c ^ 2 := by linarith
    have hc : c ^ 2 = (a - b) ^ 2 + a ^ 2 + d ^ 2 := by linarith
    have key : c ^ 2 * (a ^ 2 + b ^ 2) = (a ^ 2) ^ 2 := by
      have e1 : s - (a ^ 2 + b ^ 2) = c ^ 2 := by linarith
      have e2 : s - ((a - b) ^ 2 + a ^ 2 + d ^ 2) = a ^ 2 + b ^ 2 := by linarith
      rw [e1, e2] at h13; exact h13
    have sum0 : ((a - b) ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2) + a ^ 2 * b ^ 2 = 0 := by
      rw [hc] at key; linear_combination key
    have t1 : 0 ≤ ((a - b) ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2) :=
      mul_nonneg (add_nonneg pab pd) (add_nonneg pa pb)
    have t2 : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg pa pb
    have u1 : ((a - b) ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2) = 0 := by linarith
    have hab : a ^ 2 + b ^ 2 = 0 := by
      rcases mul_eq_zero.1 u1 with h0 | h0
      · have e1 : a = b := by have := z (show (a - b) ^ 2 ≤ 0 by linarith); linarith
        have u2 : a ^ 2 * b ^ 2 = 0 := by linarith
        rw [← e1] at u2 ⊢
        have : a ^ 2 = 0 := by rcases mul_eq_zero.1 u2 with h | h <;> exact h
        linarith
      · exact h0
    have ha : a = 0 := z (by linarith)
    have hb : b = 0 := z (by linarith)
    subst ha; subst hb
    have hcd : (c * d) ^ 2 = 0 := by rw [h] at h23; linear_combination -h23
    have hcd' : c * d = 0 := z hcd.le
    have hd : c ^ 2 = d ^ 2 := by rw [hc]; ring
    rcases mul_eq_zero.1 hcd' with h0 | h0
    · subst h0; exact ⟨rfl, rfl, rfl, z (by linarith)⟩
    · subst h0; exact ⟨rfl, rfl, z (by linarith), rfl⟩

/-- For a rotation `Q`, the matrix `(1 - tr Q) • 1 + Q + Qᵀ` has rank one: its `2 × 2`
principal minors vanish. -/
theorem so3_minors {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q * Qᵀ = 1) (hQ' : Qᵀ * Q = 1) (hdet : Q.det = 1) :
    (1 + Q 0 0 - Q 1 1 - Q 2 2) * (1 + Q 1 1 - Q 0 0 - Q 2 2) = (Q 0 1 + Q 1 0) ^ 2 ∧
    (1 + Q 0 0 - Q 1 1 - Q 2 2) * (1 + Q 2 2 - Q 0 0 - Q 1 1) = (Q 0 2 + Q 2 0) ^ 2 ∧
    (1 + Q 1 1 - Q 0 0 - Q 2 2) * (1 + Q 2 2 - Q 0 0 - Q 1 1) = (Q 1 2 + Q 2 1) ^ 2 := by
  have hadj : Q.adjugate = Qᵀ := by
    have h1 : Q * Q.adjugate = 1 := by rw [mul_adjugate, hdet, one_smul]
    calc Q.adjugate = (Qᵀ * Q) * Q.adjugate := by rw [hQ', Matrix.one_mul]
      _ = Qᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have r0 : Q 0 0 * Q 0 0 + Q 0 1 * Q 0 1 + Q 0 2 * Q 0 2 = 1 := by
    have := congrFun (congrFun hQ 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have r1 : Q 1 0 * Q 1 0 + Q 1 1 * Q 1 1 + Q 1 2 * Q 1 2 = 1 := by
    have := congrFun (congrFun hQ 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have r2 : Q 2 0 * Q 2 0 + Q 2 1 * Q 2 1 + Q 2 2 * Q 2 2 = 1 := by
    have := congrFun (congrFun hQ 2) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have c0 : Q 0 0 * Q 0 0 + Q 1 0 * Q 1 0 + Q 2 0 * Q 2 0 = 1 := by
    have := congrFun (congrFun hQ' 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have c1 : Q 0 1 * Q 0 1 + Q 1 1 * Q 1 1 + Q 2 1 * Q 2 1 = 1 := by
    have := congrFun (congrFun hQ' 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have c2 : Q 0 2 * Q 0 2 + Q 1 2 * Q 1 2 + Q 2 2 * Q 2 2 = 1 := by
    have := congrFun (congrFun hQ' 2) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  rw [adjugate_fin_three] at hadj
  have m00 : Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 = Q 0 0 := by
    have := congrFun (congrFun hadj 0) 0; simpa using this
  have m11 : Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0 = Q 1 1 := by
    have := congrFun (congrFun hadj 1) 1; simpa using this
  have m22 : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = Q 2 2 := by
    have := congrFun (congrFun hadj 2) 2; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · linear_combination c2 - r0 - r1 + 2 * m22
  · linear_combination c1 - r0 - r2 + 2 * m11
  · linear_combination c0 - r1 - r2 + 2 * m00

/-- The five linear features of a `3 × 3` matrix. -/
def feat (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 5 → ℝ :=
  ![R 2 0, R 0 0 - R 1 1, R 0 1 + R 1 0, R 1 1 - R 1 2, R 0 2 + R 1 0 - R 1 1]

/-- **Five linear features separate rotations.** -/
theorem feat_injOn : Set.InjOn feat (specialOrthogonalGroup (Fin 3) ℝ : Set _) := by
  intro R hR S hS hf
  obtain ⟨hRo, hRd⟩ := mem_specialOrthogonalGroup_iff.1 hR
  obtain ⟨hSo, hSd⟩ := mem_specialOrthogonalGroup_iff.1 hS
  have hR1 : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).1 hRo
  have hR2 : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hRo
  have hS1 : S * Sᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).1 hSo
  have hS2 : Sᵀ * S = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hSo
  set Q := Rᵀ * S with hQ
  have q1 : Q * Qᵀ = 1 := by
    rw [hQ, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS1,
      Matrix.one_mul, hR2]
  have q2 : Qᵀ * Q = 1 := by
    rw [hQ, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR1,
      Matrix.one_mul, hS2]
  have q3 : Q.det = 1 := by rw [hQ, det_mul, det_transpose, hRd, hSd, one_mul]
  obtain ⟨m1, m2, m3⟩ := so3_minors q1 q2 q3
  -- entries of `DᵀD` for `D = R - S`
  have gram : ∀ i j, (R 0 i - S 0 i) * (R 0 j - S 0 j) + (R 1 i - S 1 i) * (R 1 j - S 1 j)
      + (R 2 i - S 2 i) * (R 2 j - S 2 j) = 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - Q i j - Q j i := by
    intro i j
    have e1 := congrFun (congrFun hR2 i) j
    have e2 := congrFun (congrFun hS2 i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply] at e1 e2
    simp only [hQ, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
    linear_combination e1 + e2
  have f0 : R 2 0 = S 2 0 := by simpa [feat] using congrFun hf 0
  have f1 : R 0 0 - R 1 1 = S 0 0 - S 1 1 := by simpa [feat] using congrFun hf 1
  have f2 : R 0 1 + R 1 0 = S 0 1 + S 1 0 := by simpa [feat] using congrFun hf 2
  have f3 : R 1 1 - R 1 2 = S 1 1 - S 1 2 := by simpa [feat] using congrFun hf 3
  have f4 : R 0 2 + R 1 0 - R 1 1 = S 0 2 + S 1 0 - S 1 1 := by simpa [feat] using congrFun hf 4
  obtain ⟨a, ha⟩ : ∃ a, a = R 1 1 - S 1 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = R 1 0 - S 1 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = R 2 1 - S 2 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = R 2 2 - S 2 2 := ⟨_, rfl⟩
  have d00 : R 0 0 - S 0 0 = a := by linarith
  have d01 : R 0 1 - S 0 1 = -b := by linarith
  have d02 : R 0 2 - S 0 2 = a - b := by linarith
  have d12 : R 1 2 - S 1 2 = a := by linarith
  have d20 : R 2 0 - S 2 0 = 0 := by linarith
  have g00 := gram 0 0
  have g11 := gram 1 1
  have g22 := gram 2 2
  have g01 := gram 0 1
  have g02 := gram 0 2
  have g12 := gram 1 2
  simp only [d00, d01, d02, d12, d20, ← ha, ← hb, ← hc, ← hd, one_apply_eq] at g00 g11 g22
  rw [one_apply_ne (by decide)] at g01 g02 g12
  simp only [d00, d01, d02, d12, d20, ← ha, ← hb, ← hc, ← hd] at g01 g02 g12
  have k01 : Q 0 1 + Q 1 0 = 0 := by linear_combination g01
  have k02 : Q 0 2 + Q 2 0 = -a ^ 2 := by linear_combination g02
  have k12 : Q 1 2 + Q 2 1 = -(a ^ 2 - b * (a - b) + c * d) := by linear_combination g12
  have p0 : 1 + Q 0 0 - Q 1 1 - Q 2 2 = (3 - Q 0 0 - Q 1 1 - Q 2 2) - (a ^ 2 + b ^ 2) := by
    linear_combination g00
  have p1 : 1 + Q 1 1 - Q 0 0 - Q 2 2
      = (3 - Q 0 0 - Q 1 1 - Q 2 2) - (a ^ 2 + b ^ 2 + c ^ 2) := by linear_combination g11
  have p2 : 1 + Q 2 2 - Q 0 0 - Q 1 1
      = (3 - Q 0 0 - Q 1 1 - Q 2 2) - ((a - b) ^ 2 + a ^ 2 + d ^ 2) := by linear_combination g22
  rw [p0, p1, k01] at m1
  rw [p0, p2, k02] at m2
  rw [p1, p2, k12] at m3
  obtain ⟨ea, eb, ec, ed⟩ := kernel_core (a := a) (b := b) (c := c) (d := d)
    (s := 3 - Q 0 0 - Q 1 1 - Q 2 2) (by linear_combination g00 + g11 + g22)
    (by rw [m1]; ring) (by rw [m2]; ring) (by rw [m3]; ring)
  rw [ea] at ha d00 d02 d12
  rw [eb] at hb d01 d02
  rw [ec] at hc
  rw [ed] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end Latent
