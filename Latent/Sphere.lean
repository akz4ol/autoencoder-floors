import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.Homotopy.Contractible

/-! # Sphere data, sphere-valued decoder, arbitrary contractible latent -/
open Metric InnerProductGeometry unitInterval

namespace Latent
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem segment_ne_zero {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ -b) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) • a + t • b ≠ 0 := by
  intro h
  have e : (1 - t) • a = -(t • b) := eq_neg_of_add_eq_zero_left h
  have n := congrArg norm e
  rw [norm_neg, norm_smul, norm_smul, ha, hb, mul_one, mul_one, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by linarith)] at n
  have ht : t = 1 / 2 := by linarith
  subst ht
  apply hab
  have e2 : (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • (-b) := by
    rw [smul_neg, ← e]; congr 1; norm_num
  exact smul_right_injective V (by norm_num : (1 / 2 : ℝ) ≠ 0) e2

/-- A null-homotopic self-map of a non-contractible sphere sends some point to its antipode. -/
theorem exists_antipode (hS : ¬ ContractibleSpace (sphere (0 : V) 1))
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1)) (hf : f.Nullhomotopic) :
    ∃ y, (f y : V) = -(y : V) := by
  by_contra hcon
  have hne : ∀ y, (f y : V) ≠ -(y : V) := fun y h => hcon ⟨y, h⟩
  have nrm : ∀ x : sphere (0 : V) 1, ‖(x : V)‖ = 1 := fun x => norm_eq_of_mem_sphere x
  let L : I × sphere (0 : V) 1 → V := fun p => (1 - (p.1 : ℝ)) • (f p.2 : V) + (p.1 : ℝ) • (p.2 : V)
  have hL : ∀ p, L p ≠ 0 := fun p =>
    segment_ne_zero (nrm _) (nrm _) (hne p.2) p.1.2.1 p.1.2.2
  have cL : Continuous L := by fun_prop
  let H : I × sphere (0 : V) 1 → sphere (0 : V) 1 := fun p =>
    ⟨‖L p‖⁻¹ • L p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hL p))]⟩
  have cH : Continuous H :=
    ((cL.norm.inv₀ fun p => norm_ne_zero_iff.2 (hL p)).smul cL).subtype_mk _
  have hom : f.Homotopic (ContinuousMap.id _) := ⟨{
    toFun := H
    continuous_toFun := cH
    map_zero_left := fun x => Subtype.ext (by simp [H, L, nrm])
    map_one_left := fun x => Subtype.ext (by simp [H, L, nrm]) }⟩
  obtain ⟨c, hc⟩ := hf
  exact hS ((contractible_iff_id_nullhomotopic _).2 ⟨c, hom.symm.trans hc⟩)

/-- **Exact error floor for sphere-valued autoencoders.** Any contractible latent space, any
latent dimension: the angular reconstruction error dominates the cone `π - (K+1)·angle(z, y)`. -/
theorem sphere_floor (hS : ¬ ContractibleSpace (sphere (0 : V) 1))
    {Z : Type*} [TopologicalSpace Z] [ContractibleSpace Z]
    (E : C(sphere (0 : V) 1, Z)) (D : C(Z, sphere (0 : V) 1)) {K : ℝ}
    (hK : ∀ x y, angle (D (E x) : V) (D (E y)) ≤ K * angle (x : V) y) :
    ∃ y : sphere (0 : V) 1, ∀ z : sphere (0 : V) 1,
      Real.pi - (K + 1) * angle (z : V) y ≤ angle (D (E z) : V) z := by
  have nrm : ∀ x : sphere (0 : V) 1, ‖(x : V)‖ = 1 := fun x => norm_eq_of_mem_sphere x
  have hnull : (D.comp E).Nullhomotopic := by
    have := ((id_nullhomotopic Z).comp_left E).comp_right D
    simpa using this
  obtain ⟨y, hy⟩ := exists_antipode hS (D.comp E) hnull
  have hy' : (D (E y) : V) = -(y : V) := hy
  refine ⟨y, fun z => ?_⟩
  have h1 : angle (D (E y) : V) y = Real.pi := by
    rw [hy']; exact angle_neg_self_of_nonzero (by
      intro h; have := nrm y; rw [h, norm_zero] at this; exact zero_ne_one this)
  have t1 := angle_le_angle_add_angle (D (E y) : V) (D (E z)) y
  have t2 := angle_le_angle_add_angle (D (E z) : V) z y
  have k := hK y z
  rw [angle_comm (y : V) z] at k
  linarith

end Latent
