import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Circle data, circle-valued decoder, arbitrary simply connected latent (unconditional) -/
open Set

namespace Latent

/-- Triangle-inequality envelope. -/
theorem envelope {M : Type*} [PseudoMetricSpace M] {f : M → M} {K R : ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y) {y : M} (hy : R ≤ dist (f y) y) (z : M) :
    R - (K + 1) * dist z y ≤ dist (f z) z := by
  have h1 := dist_triangle4 (f y) (f z) z y
  have h2 := hf y z
  rw [dist_comm y z] at h2
  linarith

/-- Some data point is reconstructed as its antipode. -/
theorem circle_antipode {T : ℝ} (hT : 0 < T) {Z : Type*} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (E : C(AddCircle T, Z)) (D : C(Z, AddCircle T)) :
    ∃ y : AddCircle T, D (E y) = y + ((T / 2 : ℝ) : AddCircle T) := by
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (D (E 0))
  obtain ⟨d, ⟨-, hd⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe T).existsUnique_continuousMap_lifts D (E 0) e₀ he₀
  have hd' : ∀ z, ((d z : ℝ) : AddCircle T) = D z := fun z => congrFun hd z
  let g : ℝ → ℝ := fun t => d (E (t : AddCircle T)) - t
  have hg : Continuous g :=
    (d.continuous.comp (E.continuous.comp (AddCircle.continuous_mk' T))).sub continuous_id
  have hgT : g T = g 0 - T := by
    simp only [g, AddCircle.coe_period, QuotientAddGroup.mk_zero, sub_zero]
  -- choose an integer `n` with `T/2 + n T` in `[g 0 - T, g 0]`
  let n : ℤ := ⌊(g 0 - T / 2) / T⌋
  have hn1 : (n : ℝ) * T ≤ g 0 - T / 2 := by
    have := Int.floor_le ((g 0 - T / 2) / T)
    rwa [le_div_iff₀ hT] at this
  have hn2 : g 0 - T / 2 < ((n : ℝ) + 1) * T := by
    have := Int.lt_floor_add_one ((g 0 - T / 2) / T)
    rwa [div_lt_iff₀ hT] at this
  have hmem : T / 2 + n * T ∈ Icc (g T) (g 0) := by
    rw [hgT]; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hT.le hg.continuousOn hmem
  refine ⟨(t : AddCircle T), ?_⟩
  rw [← hd']
  have : d (E (t : AddCircle T)) = t + T / 2 + n * T := by
    simp only [g] at ht; linarith
  rw [this, AddCircle.coe_add, AddCircle.coe_add]
  have hz : (((n : ℝ) * T : ℝ) : AddCircle T) = 0 :=
    (AddCircle.coe_eq_zero_iff T).2 ⟨n, by simp⟩
  rw [hz, add_zero]

/-- **Exact error floor on the circle** (`T` is the circumference, `dist` is arc length). -/
theorem circle_floor {T : ℝ} (hT : 0 < T) {Z : Type*} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (E : C(AddCircle T, Z)) (D : C(Z, AddCircle T)) {K : ℝ}
    (hK : ∀ x y, dist (D (E x)) (D (E y)) ≤ K * dist x y) :
    ∃ y : AddCircle T, ∀ z, T / 2 - (K + 1) * dist z y ≤ dist (D (E z)) z := by
  obtain ⟨y, hy⟩ := circle_antipode hT E D
  refine ⟨y, fun z => envelope (f := fun x => D (E x)) hK (y := y) ?_ z⟩
  rw [hy, dist_eq_norm, add_sub_cancel_left, AddCircle.norm_half_period_eq, abs_of_pos hT]

end Latent
