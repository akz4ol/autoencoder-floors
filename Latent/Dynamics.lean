import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Latent-dynamics collapse -/
open Set Function

namespace Latent

/-- If every forward orbit of `F` is dense and the exact latent dynamics `G` fixes one
encoded state, then the encoder is constant. -/
theorem collapse_of_fixed {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [T1Space Z]
    {F : X → X} (hmin : ∀ x, Dense (range fun n : ℕ => F^[n] x))
    {E : X → Z} (hE : Continuous E) {G : Z → Z} (h : ∀ x, E (F x) = G (E x))
    {x₀ : X} (hfix : G (E x₀) = E x₀) (x : X) : E x = E x₀ := by
  have horb : ∀ n : ℕ, E (F^[n] x₀) = E x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', h, ih, hfix]
  have hcl : IsClosed (E ⁻¹' {E x₀}) := isClosed_singleton.preimage hE
  have hsub : range (fun n : ℕ => F^[n] x₀) ⊆ E ⁻¹' {E x₀} := by
    rintro _ ⟨n, rfl⟩; exact horb n
  have : closure (range fun n : ℕ => F^[n] x₀) ⊆ E ⁻¹' {E x₀} := closure_minimal hsub hcl
  exact this (hmin x₀ x)

/-- The image of the encoder contains a fixed point of continuous one-dimensional dynamics. -/
theorem exists_fixed_real {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    {F : X → X} {E : X → ℝ} (hE : Continuous E) {G : ℝ → ℝ} (hG : Continuous G)
    (h : ∀ x, E (F x) = G (E x)) : ∃ x₀, G (E x₀) = E x₀ := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hE.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hE.continuousOn
  have ha' : ∀ x, E a ≤ E x := fun x => ha (mem_univ x)
  have hb' : ∀ x, E x ≤ E b := fun x => hb (mem_univ x)
  have h1 : (0 : ℝ) ≤ G (E a) - E a := by have := ha' (F a); rw [h] at this; linarith
  have h2 : G (E b) - E b ≤ 0 := by have := hb' (F b); rw [h] at this; linarith
  have hc : Continuous fun x => G (E x) - E x := (hG.comp hE).sub hE
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨b, h2⟩ ⟨a, h1⟩
  exact ⟨x, by linarith⟩

/-- **Collapse theorem.** Compact connected state space, every orbit dense, scalar latent,
continuous exact latent predictor: the encoder is constant. -/
theorem collapse_real {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    {F : X → X} (hmin : ∀ x, Dense (range fun n : ℕ => F^[n] x))
    {E : X → ℝ} (hE : Continuous E) {G : ℝ → ℝ} (hG : Continuous G)
    (h : ∀ x, E (F x) = G (E x)) : ∀ x y, E x = E y := by
  obtain ⟨x₀, hx₀⟩ := exists_fixed_real hE hG h
  intro x y
  rw [collapse_of_fixed hmin hE h hx₀ x, collapse_of_fixed hmin hE h hx₀ y]

/-- Clamping to `[m, M]` is 1-Lipschitz. -/
theorem clamp_lip (m M a b : ℝ) : |max m (min M a) - max m (min M b)| ≤ |a - b| := by
  rw [max_comm m, max_comm m, min_comm M, min_comm M]
  have h := abs_min_sub_min_le_max a M b M
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
  exact (abs_max_sub_max_le_abs _ _ _).trans h

/-- **Quantitative collapse.** With one-step latent prediction error at most `ε` and an
`L`-Lipschitz scalar predictor, some orbit moves at most `ε (1 + L + ... + L^(n-1))` in latent
space during its first `n` steps. No recurrence assumption is needed. -/
theorem approx_collapse {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    {F : X → X} {E : X → ℝ} (hE : Continuous E) {G : ℝ → ℝ} {L ε : ℝ} (hL : 0 ≤ L)
    (hG : ∀ a b, |G a - G b| ≤ L * |a - b|) (hcont : Continuous G)
    (herr : ∀ x, |E (F x) - G (E x)| ≤ ε) :
    ∃ x₀, ∀ n : ℕ, |E (F^[n] x₀) - E x₀| ≤ ε * ∑ i ∈ Finset.range n, L ^ i := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hE.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hE.continuousOn
  have ha' : ∀ x, E a ≤ E x := fun x => ha (mem_univ x)
  have hb' : ∀ x, E x ≤ E b := fun x => hb (mem_univ x)
  let C : ℝ → ℝ := fun t => max (E a) (min (E b) (G t))
  have hC : ∀ x, max (E a) (min (E b) (E x)) = E x := fun x => by
    rw [min_eq_right (hb' x), max_eq_right (ha' x)]
  have hCc : Continuous fun x => C (E x) - E x :=
    (continuous_const.max (continuous_const.min (hcont.comp hE))).sub hE
  have h1 : (0 : ℝ) ≤ C (E a) - E a := sub_nonneg.2 (le_max_left _ _)
  have h2 : C (E b) - E b ≤ 0 := sub_nonpos.2 (max_le (hb' a) (min_le_left _ _))
  obtain ⟨x₀, hx₀⟩ := mem_range_of_exists_le_of_exists_ge hCc ⟨b, h2⟩ ⟨a, h1⟩
  have hfix : C (E x₀) = E x₀ := by linarith
  refine ⟨x₀, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', geom_sum_succ]
    set y := F^[n] x₀
    have s1 : |E (F y) - C (E y)| ≤ ε := by
      rw [← hC (F y)]; exact (clamp_lip _ _ _ _).trans (herr y)
    have s2 : |C (E y) - C (E x₀)| ≤ L * |E y - E x₀| := (clamp_lip _ _ _ _).trans (hG _ _)
    have s3 := mul_le_mul_of_nonneg_left ih hL
    have s4 := abs_sub_le (E (F y)) (C (E y)) (E x₀)
    rw [hfix] at s2
    have : ε * (L * ∑ i ∈ Finset.range n, L ^ i + 1)
        = L * (ε * ∑ i ∈ Finset.range n, L ^ i) + ε := by ring
    linarith

end Latent
