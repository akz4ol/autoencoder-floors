import Latent.Circle

/-! # The circle floor is attained
For `K ≥ 1` one explicit scalar autoencoder meets the floor of `circle_floor` at every point. -/
open Set

namespace Latent

/-- The folding encoder on one period: rise with slope 1, return with slope `K`. -/
noncomputable def fold (T K t : ℝ) : ℝ := min t (K * (T - t))

theorem fold_continuous (T K : ℝ) : Continuous (fold T K) := by unfold fold; fun_prop

variable {T K : ℝ}

theorem fold_lip (hK : 1 ≤ K) (s t : ℝ) : |fold T K s - fold T K t| ≤ K * |s - t| := by
  have h := abs_min_sub_min_le_max s (K * (T - s)) t (K * (T - t))
  refine h.trans (max_le ?_ (le_of_eq ?_))
  · nlinarith [abs_nonneg (s - t)]
  · rw [show K * (T - s) - K * (T - t) = K * -(s - t) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)]

theorem fold_nonneg (hK : 1 ≤ K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) : 0 ≤ fold T K t :=
  le_min h0 (mul_nonneg (by linarith) (by linarith))

/-- The fold is `K`-Lipschitz for arc length, also across the cut. -/
theorem fold_lip_wrap (hK : 1 ≤ K) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (n : ℤ) :
    |fold T K s - fold T K t| ≤ K * |s - t - n * T| := by
  have hT : 0 < T := lt_of_le_of_lt hs.1 hs.2
  have hK0 : (0 : ℝ) ≤ K := by linarith
  -- one-sided wrap estimate
  have wrap : ∀ {a b : ℝ}, a ∈ Ico 0 T → b ∈ Ico 0 T →
      |fold T K a - fold T K b| ≤ K * (T - b + a) := by
    intro a b ha hb
    have a0 := fold_nonneg hK ha.1 ha.2.le
    have b0 := fold_nonneg hK hb.1 hb.2.le
    have a1 : fold T K a ≤ K * a := (min_le_left _ _).trans (by nlinarith [ha.1])
    have b1 : fold T K b ≤ K * (T - b) := min_le_right _ _
    have p1 : 0 ≤ K * a := mul_nonneg hK0 ha.1
    have p2 : 0 ≤ K * (T - b) := mul_nonneg hK0 (by linarith [hb.2])
    rw [abs_le]
    constructor <;> nlinarith
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    have h1 : T - t + s ≤ s - t - n * T := by nlinarith
    calc _ ≤ K * (T - t + s) := wrap hs ht
      _ ≤ K * |s - t - n * T| := by gcongr; exact h1.trans (le_abs_self _)
  · simpa using fold_lip (T := T) hK s t
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : T - s + t ≤ -(s - t - n * T) := by nlinarith
    rw [abs_sub_comm (fold T K s)]
    calc _ ≤ K * (T - s + t) := wrap ht hs
      _ ≤ K * |s - t - n * T| := by gcongr; exact h1.trans (neg_le_abs _)

/-- **The floor is attained.** For every circumference `T > 0` and every `K ≥ 1` there are a
continuous scalar encoder, a continuous decoder and a point `y` such that the round trip is
`K`-Lipschitz and its error equals `max 0 (T/2 - (K+1) dist z y)` at every `z`. -/
theorem circle_attained (hT : 0 < T) (hK : 1 ≤ K) :
    ∃ (E : C(AddCircle T, ℝ)) (D : C(ℝ, AddCircle T)) (y : AddCircle T),
      (∀ x z, dist (D (E x)) (D (E z)) ≤ K * dist x z) ∧
      ∀ z, dist (D (E z)) z = max 0 (T / 2 - (K + 1) * dist z y) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hends : fold T K 0 = fold T K T := by simp [fold, hT.le, mul_nonneg (by linarith : (0:ℝ) ≤ K) hT.le]
  let E : C(AddCircle T, ℝ) := ⟨AddCircle.liftIco T 0 (fold T K),
    AddCircle.liftIco_zero_continuous hends (fold_continuous T K).continuousOn⟩
  let D : C(ℝ, AddCircle T) := ⟨fun s => (s : AddCircle T), AddCircle.continuous_mk' T⟩
  have rep : ∀ x : AddCircle T, ∃ t ∈ Ico 0 T, (t : AddCircle T) = x := fun x => by
    have := AddCircle.coe_image_Ico_eq T 0
    rw [zero_add] at this
    exact (this ▸ mem_univ x : x ∈ ((↑) : ℝ → AddCircle T) '' Ico 0 T)
  have hE : ∀ t ∈ Ico 0 T, E (t : AddCircle T) = fold T K t := fun t ht =>
    AddCircle.liftIco_zero_coe_apply (f := fold T K) ht
  have small : ∀ u : ℝ, |u| ≤ T / 2 → ‖(u : AddCircle T)‖ = |u| := fun u hu =>
    (AddCircle.norm_coe_eq_abs_iff T hT.ne').2 (by rwa [abs_of_pos hT])
  have nle : ∀ u : ℝ, ‖(u : AddCircle T)‖ ≤ |u| := fun u => by
    by_cases hu : |u| ≤ T / 2
    · exact (small u hu).le
    · have := AddCircle.norm_le_half_period T hT.ne' (x := (u : AddCircle T))
      rw [abs_of_pos hT] at this
      linarith
  have hk1 : 0 < K + 1 := by linarith
  set c := T - T / (2 * (K + 1)) with hc
  have hcK : (K + 1) * c = (K + 1) * T - T / 2 := by rw [hc]; field_simp
  refine ⟨E, D, (c : AddCircle T), ?_, ?_⟩
  · intro x z
    obtain ⟨s, hs, rfl⟩ := rep x
    obtain ⟨t, ht, rfl⟩ := rep z
    rw [hE s hs, hE t ht, dist_eq_norm, dist_eq_norm]
    change ‖((fold T K s : ℝ) : AddCircle T) - ((fold T K t : ℝ) : AddCircle T)‖
      ≤ K * ‖(s : AddCircle T) - (t : AddCircle T)‖
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.norm_eq T (x := s - t)]
    exact (nle _).trans (fold_lip_wrap hK hs ht _)
  · intro z
    obtain ⟨t, ht, rfl⟩ := rep z
    rw [hE t ht, dist_eq_norm, dist_eq_norm]
    change ‖((fold T K t : ℝ) : AddCircle T) - (t : AddCircle T)‖
      = max 0 (T / 2 - (K + 1) * ‖(t : AddCircle T) - (c : AddCircle T)‖)
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
    by_cases hg : t ≤ K * (T - t)
    · -- reconstructed exactly
      have e1 : fold T K t = t := min_eq_left hg
      rw [e1, sub_self]
      have far : T / (2 * (K + 1)) ≤ ‖((t - c : ℝ) : AddCircle T)‖ := by
        have key : (K + 1) * (T / (2 * (K + 1))) = T / 2 := by field_simp
        rw [AddCircle.norm_eq T]
        set n := round (T⁻¹ * (t - c))
        rcases le_or_gt 0 n with hn | hn
        · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
          refine le_trans ?_ (neg_le_abs _)
          have h1 : (K + 1) * (T / (2 * (K + 1))) ≤ (K + 1) * -(t - c - n * T) := by
            have : 0 ≤ (K + 1) * (n * T) := by positivity
            rw [key]; nlinarith
          exact le_of_mul_le_mul_left h1 hk1
        · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
          refine le_trans ?_ (le_abs_self _)
          have : 0 ≤ T := hT.le
          have h2 : T ≤ -(n * T) := by nlinarith
          have h3 : 0 ≤ t := ht.1
          rw [hc]; linarith
      have key : (K + 1) * (T / (2 * (K + 1))) = T / 2 := by field_simp
      have := mul_le_mul_of_nonneg_left far hk1.le
      rw [max_eq_left (by linarith)]
      simp
    · -- inside the gap
      push Not at hg
      have e1 : fold T K t = K * (T - t) := min_eq_right hg.le
      rw [e1]
      have hlt : |(K + 1) * (t - c)| ≤ T / 2 := by
        rw [abs_le]
        have := ht.2
        constructor <;> nlinarith
      have hdist : |t - c| ≤ T / 2 := by
        rw [abs_mul, abs_of_pos hk1] at hlt
        nlinarith [abs_nonneg (t - c)]
      rw [small _ hdist]
      have hsplit : K * (T - t) - t = -((K + 1) * (t - c)) - T / 2 := by nlinarith
      rw [hsplit]
      rw [abs_mul, abs_of_pos hk1] at hlt
      rw [max_eq_right (by linarith)]
      -- choose the representative of absolute value at most `T/2`
      rcases le_total 0 (t - c) with hs | hs
      · have : ((-((K + 1) * (t - c)) - T / 2 : ℝ) : AddCircle T)
            = ((T / 2 - (K + 1) * (t - c) : ℝ) : AddCircle T) := by
          rw [show (T / 2 - (K + 1) * (t - c) : ℝ) = (-((K + 1) * (t - c)) - T / 2) + T by ring,
            AddCircle.coe_add_period]
        rw [abs_of_nonneg hs] at hlt ⊢
        have p : 0 ≤ (K + 1) * (t - c) := mul_nonneg hk1.le hs
        rw [this, small _ (by rw [abs_of_nonneg (by linarith)]; linarith),
          abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos hs] at hlt ⊢
        have p : 0 ≤ (K + 1) * -(t - c) := mul_nonneg hk1.le (by linarith)
        have e : -((K + 1) * (t - c)) - T / 2 = -(T / 2 - (K + 1) * -(t - c)) := by ring
        rw [e, small _ (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith), abs_neg,
          abs_of_nonneg (by linarith)]

end Latent
