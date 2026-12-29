import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Error floors on general spaces
`HomotopyRadius M r` says that a continuous self-map moving every point by less than `r` is
homotopic to the identity. On a closed Riemannian manifold the injectivity radius has this
property. -/

namespace Latent
variable {M Z : Type*} [PseudoMetricSpace M] [TopologicalSpace Z]

/-- Self-maps displacing all points by less than `r` are homotopic to the identity. -/
def HomotopyRadius (M : Type*) [PseudoMetricSpace M] (r : ℝ) : Prop :=
  ∀ f : C(M, M), (∀ x, dist (f x) x < r) → f.Homotopic (ContinuousMap.id M)

/-- **Error floor, general form.** If the round trip `D ∘ E` is not homotopic to the identity
and is `K`-Lipschitz, its error dominates a cone of height `r` and slope `K + 1`. -/
theorem floor_of_not_homotopic {r : ℝ} (hr : HomotopyRadius M r) (E : C(M, Z)) (D : C(Z, M))
    (hne : ¬ (D.comp E).Homotopic (ContinuousMap.id M)) {K : ℝ}
    (hK : ∀ x y, dist (D (E x)) (D (E y)) ≤ K * dist x y) :
    ∃ y, ∀ z, r - (K + 1) * dist z y ≤ dist (D (E z)) z := by
  have h : ∃ y, r ≤ dist (D (E y)) y := by
    by_contra hcon
    exact hne (hr (D.comp E) fun x => lt_of_not_ge fun hx => hcon ⟨x, hx⟩)
  obtain ⟨y, hy⟩ := h
  refine ⟨y, fun z => ?_⟩
  have h1 := dist_triangle4 (D (E y)) (D (E z)) z y
  have h2 := hK y z
  rw [dist_comm y z] at h2
  linarith

/-- **Error floor for contractible latents**, such as every Euclidean latent space. -/
theorem floor_of_contractible [ContractibleSpace Z] (hM : ¬ ContractibleSpace M) {r : ℝ}
    (hr : HomotopyRadius M r) (E : C(M, Z)) (D : C(Z, M)) {K : ℝ}
    (hK : ∀ x y, dist (D (E x)) (D (E y)) ≤ K * dist x y) :
    ∃ y, ∀ z, r - (K + 1) * dist z y ≤ dist (D (E z)) z := by
  refine floor_of_not_homotopic hr E D (fun hom => hM ?_) hK
  have hnull : (D.comp E).Nullhomotopic := by
    have := ((id_nullhomotopic Z).comp_left E).comp_right D
    simpa using this
  obtain ⟨c, hc⟩ := hnull
  exact (contractible_iff_id_nullhomotopic M).2 ⟨c, hom.symm.trans hc⟩

/-- **Failure ball.** Every point closer than `(r - ε) / (K + 1)` to `y` has error above `ε`. -/
theorem failure_ball {r K ε : ℝ} (hK : 0 ≤ K) {f : M → M} {y : M}
    (h : ∀ z, r - (K + 1) * dist z y ≤ dist (f z) z) {z : M}
    (hz : dist z y < (r - ε) / (K + 1)) : ε < dist (f z) z := by
  have h1 : (0 : ℝ) < K + 1 := by linarith
  have h2 := (lt_div_iff₀ h1).1 hz
  have h3 := h z
  rw [mul_comm] at h2
  linarith

end Latent
