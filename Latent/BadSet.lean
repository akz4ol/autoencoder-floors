import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.IntermediateValue

/-! # How small can the failure set of a K-Lipschitz autoencoder be? -/
open Set MeasureTheory Measure
open scoped NNReal ENNReal

namespace Latent

/-- Every perfectly reconstructed point whose fibre is not a singleton is the reconstruction
of a badly reconstructed point. -/
theorem good_subset {V Z : Type*} {E : V → Z} {D : Z → V} {M N : Set V}
    (hN : ∀ x ∈ M, x ∉ N → ∃ y ∈ M, y ≠ x ∧ E y = E x) :
    {x ∈ M | D (E x) = x} ⊆ (fun x => D (E x)) '' {x ∈ M | D (E x) ≠ x} ∪ N := by
  rintro x ⟨hxM, hx⟩
  by_cases h : x ∈ N
  · exact Or.inr h
  · obtain ⟨y, hyM, hyx, hE⟩ := hN x hxM h
    refine Or.inl ⟨y, ⟨hyM, fun h' => hyx ?_⟩, ?_⟩
    · rw [← h', hE, hx]
    · change D (E y) = x
      rw [hE, hx]

/-- **General measure law.** -/
theorem measure_law {V Z : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : V → Z} {D : Z → V} {M N : Set V} {K : ℝ≥0} {d : ℝ} (hd : 0 ≤ d)
    (hK : LipschitzOnWith K (fun x => D (E x)) M) (hN0 : μH[d] N = 0)
    (hN : ∀ x ∈ M, x ∉ N → ∃ y ∈ M, y ≠ x ∧ E y = E x) :
    μH[d] M ≤ ((K : ℝ≥0∞) ^ d + 1) * μH[d] {x ∈ M | D (E x) ≠ x} := by
  set B := {x ∈ M | D (E x) ≠ x} with hB
  have hKB : LipschitzOnWith K (fun x => D (E x)) B := hK.mono fun x hx => hx.1
  have hG : μH[d] {x ∈ M | D (E x) = x} ≤ (K : ℝ≥0∞) ^ d * μH[d] B :=
    calc μH[d] {x ∈ M | D (E x) = x}
        ≤ μH[d] ((fun x => D (E x)) '' B ∪ N) := measure_mono (good_subset hN)
      _ ≤ μH[d] ((fun x => D (E x)) '' B) + μH[d] N := measure_union_le _ _
      _ ≤ (K : ℝ≥0∞) ^ d * μH[d] B := by
          rw [hN0, add_zero]; exact hKB.hausdorffMeasure_image_le hd
  have hM : M ⊆ {x ∈ M | D (E x) = x} ∪ B := fun x hx => by
    by_cases h : D (E x) = x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  calc μH[d] M ≤ μH[d] {x ∈ M | D (E x) = x} + μH[d] B :=
        (measure_mono hM).trans (measure_union_le _ _)
    _ ≤ (K : ℝ≥0∞) ^ d * μH[d] B + μH[d] B := by gcongr
    _ = _ := by rw [add_mul, one_mul]

/-- On a set without cut points, a scalar encoder has at most two singleton fibres. -/
theorem singleton_fibres_finite {V : Type*} [TopologicalSpace V] {M : Set V} {E : V → ℝ}
    (hE : ContinuousOn E M) (hcut : ∀ x ∈ M, IsPreconnected (M \ {x})) :
    {x ∈ M | ¬ ∃ y ∈ M, y ≠ x ∧ E y = E x}.Finite := by
  have key : ∀ x ∈ {x ∈ M | ¬ ∃ y ∈ M, y ≠ x ∧ E y = E x},
      (∀ y ∈ M, y ≠ x → E x < E y) ∨ (∀ y ∈ M, y ≠ x → E y < E x) := by
    rintro x ⟨hxM, hx⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    obtain ⟨a, ha, hax, hab⟩ := h1
    obtain ⟨b, hb, hbx, hbb⟩ := h2
    have := (hcut x hxM).intermediate_value (f := E) ⟨ha, hax⟩ ⟨hb, hbx⟩
      (hE.mono sdiff_subset) ⟨hab, hbb⟩
    obtain ⟨y, ⟨hyM, hyx⟩, hy⟩ := this
    exact hx ⟨y, hyM, hyx, hy⟩
  have h1 : {x ∈ M | ∀ y ∈ M, y ≠ x → E x < E y}.Subsingleton := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    by_contra h
    exact lt_asymm (hx' y hy (Ne.symm h)) (hy' x hx h)
  have h2 : {x ∈ M | ∀ y ∈ M, y ≠ x → E y < E x}.Subsingleton := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    by_contra h
    exact lt_asymm (hx' y hy (Ne.symm h)) (hy' x hx h)
  refine (h1.finite.union h2.finite).subset fun x hx => ?_
  rcases key x hx with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨hx.1, h⟩

/-- **Failure-set law for a scalar latent.** `M` is any set with no cut points (a circle, any
simple closed curve, a 2-connected metric graph); the decoder is arbitrary. -/
theorem scalar_latent_law {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {M : Set V} (hcut : ∀ x ∈ M, IsPreconnected (M \ {x})) {E : V → ℝ} {D : ℝ → V}
    (hE : ContinuousOn E M) {K : ℝ≥0} (hK : LipschitzOnWith K (fun x => D (E x)) M) :
    μH[1] M ≤ ((K : ℝ≥0∞) + 1) * μH[1] {x ∈ M | D (E x) ≠ x} := by
  have hfin := singleton_fibres_finite hE hcut
  have := nullSingletonClass_hausdorff V one_pos
  have h := measure_law (d := 1) zero_le_one hK (hfin.measure_zero μH[1])
    (fun x hx hxN => by by_contra h; exact hxN ⟨hx, h⟩)
  simpa using h

/-- A simple closed curve, given as an injective-mod-period path, has no cut points. -/
theorem closed_curve_no_cut {V : Type*} [TopologicalSpace V] {γ : ℝ → V} {T : ℝ} (hT : 0 < T)
    (hγ : Continuous γ) (hper : Function.Periodic γ T)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n * T) :
    ∀ x ∈ range γ, IsPreconnected (range γ \ {x}) := by
  rintro _ ⟨a, rfl⟩
  have : range γ \ {γ a} = γ '' Ioo a (a + T) := by
    ext v; constructor
    · rintro ⟨⟨t, rfl⟩, hne⟩
      obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico hT t a
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, hst.symm⟩
      rintro rfl; exact hne hst
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, rfl⟩, fun h => ?_⟩
      obtain ⟨n, hn⟩ := hinj a s (Eq.symm h)
      have h1 : 0 < (n : ℝ) * T := by linarith [hs.1]
      have h2 : (n : ℝ) * T < 1 * T := by linarith [hs.2]
      have h3 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hT.le
      have h4 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h2 hT.le
      have h5 : (0 : ℤ) < n := by exact_mod_cast h3
      have h6 : n < (1 : ℤ) := by exact_mod_cast h4
      omega
  rw [this]
  exact isPreconnected_Ioo.image γ hγ.continuousOn

end Latent
