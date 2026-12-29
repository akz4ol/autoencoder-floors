import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The floor on spheres is attained in every dimension -/
open Metric InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace

namespace Latent

theorem sin_mul_le {K x : ℝ} (hK : 1 ≤ K) (h0 : 0 ≤ x) (h1 : K * x ≤ Real.pi) :
    Real.sin (K * x) ≤ K * Real.sin x := by
  have hK0 : 0 < K := by linarith
  obtain ⟨-, hc⟩ := strictConcaveOn_sin_Icc.concaveOn
  have h := hc (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show K * x ∈ Set.Icc 0 Real.pi from ⟨by positivity, h1⟩) (a := 1 - 1 / K) (b := 1 / K)
    (by rw [sub_nonneg, div_le_one hK0]; exact hK) (by positivity) (by ring)
  have e : (1 / K) * (K * x) = x := by field_simp
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, e] at h
  calc Real.sin (K * x) = K * (1 / K * Real.sin (K * x)) := by field_simp
    _ ≤ K * Real.sin x := by gcongr

theorem one_sub_cos_le {K a b : ℝ} (hK : 1 ≤ K) (hab : |b| ≤ K * |a|) (ha : |a| ≤ Real.pi)
    (hb : |b| ≤ Real.pi) : 1 - Real.cos b ≤ K ^ 2 * (1 - Real.cos a) := by
  rw [← Real.cos_abs a, ← Real.cos_abs b]
  set A := |a|
  set B := |b|
  have hA : 0 ≤ A := abs_nonneg a
  have hB : 0 ≤ B := abs_nonneg b
  have key : Real.sin (B / 2) ≤ K * Real.sin (A / 2) := by
    have hs : 0 ≤ Real.sin (A / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rcases le_total B A with h | h
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := B / 2) (y := A / 2)
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      nlinarith
    · rcases hA.eq_or_lt with h0 | h0
      · have : B = 0 := by rw [← h0] at hab; linarith
        simp [this, ← h0]
      · have hL : 1 ≤ B / A := by rw [le_div_iff₀ h0]; linarith
        have hL' : B / A ≤ K := by rw [div_le_iff₀ h0]; exact hab
        have e : B / A * (A / 2) = B / 2 := by field_simp
        have := sin_mul_le hL (by positivity : 0 ≤ A / 2) (by rw [e]; linarith [Real.pi_pos])
        rw [e] at this
        nlinarith
  have hs : 0 ≤ Real.sin (B / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have e : ∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have := Real.cos_sq' (x / 2)
    have h2 := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    linarith
  rw [e, e]
  nlinarith [mul_self_le_mul_self hs key]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_eq_cos {x z : V} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ⟪x, z⟫ = Real.cos (angle x z) := by
  rw [cos_angle, hx, hz]; simp

theorem chord_eq {x z : V} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖x - z‖ = 2 * Real.sin (angle x z / 2) := by
  have h0 := angle_nonneg x z
  have h1 := angle_le_pi x z
  have hs : 0 ≤ Real.sin (angle x z / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), @norm_sub_sq_real, inner_eq_cos hx hz, hx, hz]
  have := Real.cos_sq' (angle x z / 2)
  have h2 := Real.cos_two_mul (angle x z / 2)
  rw [show 2 * (angle x z / 2) = angle x z by ring] at h2
  linarith

/-- On unit spheres a bound for chords gives the same bound for angles. -/
theorem angle_lip_of_chord {f : V → V} (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ x z, ‖x‖ = 1 → ‖z‖ = 1 → ‖f x - f z‖ ≤ K * ‖x - z‖) {x z : V} (hx : ‖x‖ = 1)
    (hz : ‖z‖ = 1) : angle (f x) (f z) ≤ K * angle x z := by
  set d := angle x z with hd
  have h0 : 0 ≤ d := angle_nonneg x z
  have h1 : d ≤ Real.pi := angle_le_pi x z
  rcases h1.eq_or_lt with h1 | h1
  · rw [h1]; nlinarith [angle_le_pi (f x) (f z), Real.pi_pos]
  rcases h0.eq_or_lt with h0 | h0
  · have : x = z := by
      have := chord_eq hx hz
      rw [← hd, ← h0] at this
      simpa [sub_eq_zero] using this
    rw [← h0, this, angle_self (by intro h; have := hf z hz; simp [h] at this)]; simp
  have hs : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi h0 h1
  obtain ⟨e, he, hxe, hze⟩ : ∃ e : V, ‖e‖ = 1 ∧ ⟪x, e⟫ = 0 ∧
      z = Real.cos d • x + Real.sin d • e := by
    have hxz : ⟪x, z⟫ = Real.cos d := inner_eq_cos hx hz
    refine ⟨(Real.sin d)⁻¹ • (z - Real.cos d • x), ?_, ?_, ?_⟩
    · have : ‖z - Real.cos d • x‖ = Real.sin d := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hs.le, @norm_sub_sq_real, inner_smul_right, norm_smul,
          real_inner_comm, hxz, hx, hz, mul_one, Real.norm_eq_abs, sq_abs, Real.sin_sq]
        ring
      rw [norm_smul, this, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne']
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, hxz, real_inner_self_eq_norm_sq, hx]
      ring
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
  let p : ℝ → V := fun t => Real.cos t • x + Real.sin t • e
  have hin : ∀ s t, ⟪p s, p t⟫ = Real.cos (s - t) := by
    intro s t
    have hex : ⟪e, x⟫ = 0 := by rw [real_inner_comm]; exact hxe
    simp only [p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hxe, hex,
      real_inner_self_eq_norm_sq, hx, he, Real.cos_sub]
    simp; ring
  have hp : ∀ t, ‖p t‖ = 1 := fun t => by
    have := hin t t
    rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hang : ∀ s t, 0 ≤ t - s → t - s ≤ Real.pi → angle (p s) (p t) = t - s := by
    intro s t h h'
    rw [angle, hin, hp, hp, ← Real.cos_neg, neg_sub]
    simpa using Real.arccos_cos h h'
  have step : ∀ s t, 0 ≤ t - s → t - s ≤ Real.pi →
      angle (f (p s)) (f (p t)) ≤ 2 * Real.arcsin (K * Real.sin ((t - s) / 2)) := by
    intro s t h2 h3
    have c := h _ _ (hp s) (hp t)
    rw [chord_eq (hf _ (hp s)) (hf _ (hp t)), chord_eq (hp s) (hp t), hang s t h2 h3] at c
    have a0 := angle_nonneg (f (p s)) (f (p t))
    have a1 := angle_le_pi (f (p s)) (f (p t))
    have := Real.monotone_arcsin
      (show Real.sin (angle (f (p s)) (f (p t)) / 2) ≤ K * Real.sin ((t - s) / 2) by linarith)
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at this
    linarith
  have chain : ∀ δ, 0 ≤ δ → δ ≤ Real.pi → ∀ n : ℕ,
      angle (f (p 0)) (f (p (n * δ))) ≤ n * (2 * Real.arcsin (K * Real.sin (δ / 2))) := by
    intro δ hδ hδ' n
    induction n with
    | zero => simp [angle_self (show f (p 0) ≠ 0 by
        intro h; have := hf _ (hp 0); simp [h] at this)]
    | succ n ih =>
      have s := step (n * δ) ((n + 1 : ℕ) * δ) (by push_cast; linarith) (by push_cast; linarith)
      rw [show ((n + 1 : ℕ) : ℝ) * δ - n * δ = δ by push_cast; ring] at s
      have := angle_le_angle_add_angle (f (p 0)) (f (p (n * δ))) (f (p ((n + 1 : ℕ) * δ)))
      push_cast at *
      linarith
  have bound : ∀ n : ℕ, angle (f x) (f z) ≤
      ((n + 1 : ℕ) : ℝ) * (2 * Real.arcsin (K * Real.sin (d / ((n + 1 : ℕ) : ℝ) / 2))) := by
    intro n
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have := chain (d / ((n + 1 : ℕ) : ℝ)) (by positivity)
      ((div_le_self h0.le (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans h1.le)
      (n + 1)
    rw [mul_div_cancel₀ _ hn.ne'] at this
    have e0 : p 0 = x := by simp [p]
    rwa [e0, show p d = z from hze.symm] at this
  have hder : HasDerivAt (fun t : ℝ => 2 * Real.arcsin (K * Real.sin (d * t / 2))) (K * d) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => d * t / 2) (d / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).div_const 2
    have h2 := (h1.sin).const_mul K
    have h3 : HasDerivAt Real.arcsin (1 / √(1 - (K * Real.sin (d * 0 / 2)) ^ 2))
        (K * Real.sin (d * 0 / 2)) := Real.hasDerivAt_arcsin (by simp) (by simp)
    have h4 := (h3.comp (0 : ℝ) h2).const_mul 2
    refine h4.congr_deriv ?_
    rw [mul_zero, zero_div, Real.sin_zero, Real.cos_zero, mul_zero]
    norm_num
    ring
  have lim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (2 * Real.arcsin (K * Real.sin (d / ((n + 1 : ℕ) : ℝ) / 2)))) atTop (𝓝 (K * d)) := by
    have hs := hder.tendsto_slope_zero
    have hu : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      · exact inv_ne_zero (by positivity)
    refine (hs.comp hu).congr fun n => ?_
    simp [div_eq_mul_inv]
  exact ge_of_tendsto' lim bound

/-! ### The fold and its two factors -/

/-- New distance from `y` for a point at distance `t`. -/
noncomputable def rad (K t : ℝ) : ℝ := max t (Real.pi - K * t)

/-- Encoder: the component orthogonal to `y`, rescaled to length `π - rad`. -/
noncomputable def enc (K : ℝ) (y x : V) : V :=
  ((Real.pi - rad K (angle x y)) / Real.sin (angle x y)) • (x - ⟪y, x⟫ • y)

/-- Decoder: the exponential map of the sphere at `-y`. -/
noncomputable def dec (y v : V) : V := -(Real.cos ‖v‖ • y) + Real.sinc ‖v‖ • v

theorem rad_le {K t : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) : rad K t ≤ Real.pi :=
  max_le h1 (by nlinarith)

theorem rad_nonneg {K t : ℝ} (h0 : 0 ≤ t) : 0 ≤ rad K t := h0.trans (le_max_left _ _)

theorem rad_lip {K : ℝ} (hK : 1 ≤ K) (s t : ℝ) : |rad K s - rad K t| ≤ K * |s - t| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · nlinarith [abs_nonneg (s - t)]
  · rw [show Real.pi - K * s - (Real.pi - K * t) = -(K * (s - t)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)]

theorem sin_rad_le {K t : ℝ} (hK : 1 ≤ K) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    Real.sin (rad K t) ≤ K * Real.sin t := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  rcases le_total t (Real.pi - K * t) with h | h
  · rw [rad, max_eq_right h, Real.sin_pi_sub]
    exact sin_mul_le hK h0 (by linarith)
  · rw [rad, max_eq_left h]; nlinarith

theorem rad_of_sin_eq_zero {K t : ℝ} (hK : 1 ≤ K) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi)
    (hs : Real.sin t = 0) : rad K t = Real.pi := by
  have : t = 0 ∨ t = Real.pi := by
    by_contra h
    push Not at h
    exact (Real.sin_pos_of_pos_of_lt_pi (h0.lt_of_ne' h.1) (h1.lt_of_ne h.2)).ne' hs
  rcases this with rfl | rfl
  · simp [rad, Real.pi_pos.le]
  · exact max_eq_left (by nlinarith [Real.pi_pos])

theorem norm_comp {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - ⟪y, x⟫ • y‖ = Real.sin (angle x y) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg x y) (angle_le_pi x y)
  have h := inner_eq_cos hx hy
  rw [← sq_eq_sq₀ (norm_nonneg _) hs, @norm_sub_sq_real, inner_smul_right, norm_smul,
    real_inner_comm, h, hx, hy, mul_one, Real.norm_eq_abs, sq_abs, Real.sin_sq]
  ring

theorem inner_comp {x y : V} (hy : ‖y‖ = 1) : ⟪y, x - ⟪y, x⟫ • y⟫ = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy]; ring

theorem norm_enc {K : ℝ} (hK : 1 ≤ K) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖enc K y x‖ = Real.pi - rad K (angle x y) := by
  have h0 := angle_nonneg x y
  have h1 := angle_le_pi x y
  have hr := rad_le (by linarith : (0 : ℝ) ≤ K) h0 h1
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  rw [enc, norm_smul, norm_comp hx hy, norm_div, Real.norm_of_nonneg hs,
    Real.norm_of_nonneg (by linarith)]
  rcases hs.eq_or_lt with h | h
  · rw [← h, rad_of_sin_eq_zero hK h0 h1 h.symm]; simp
  · field_simp

theorem dec_enc {K : ℝ} (hK : 1 ≤ K) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dec y (enc K y x) = Real.cos (rad K (angle x y)) • y +
      (Real.sin (rad K (angle x y)) / Real.sin (angle x y)) • (x - ⟪y, x⟫ • y) := by
  have e : ∀ r : ℝ, Real.sinc r * r = Real.sin r := fun r => by
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · rw [Real.sinc_of_ne_zero h]; field_simp
  rw [dec, norm_enc hK hx hy, enc, smul_smul, ← mul_div_assoc, e, Real.sin_pi_sub, Real.cos_pi_sub,
    neg_smul, neg_neg]

theorem norm_dec {y v : V} (hy : ‖y‖ = 1) (hv : ⟪y, v⟫ = 0) : ‖dec y v‖ = 1 := by
  have hv' : ⟪v, y⟫ = 0 := by rw [real_inner_comm]; exact hv
  have e : Real.sinc ‖v‖ * ‖v‖ = Real.sin ‖v‖ := by
    rcases eq_or_ne ‖v‖ 0 with h | h
    · simp [h]
    · rw [Real.sinc_of_ne_zero h]; field_simp
  have : ‖dec y v‖ ^ 2 = 1 := by
    rw [dec, @norm_add_sq_real, norm_neg, inner_neg_left, inner_smul_left, inner_smul_right, hv,
      norm_smul, norm_smul, hy, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, ← mul_pow (Real.sinc ‖v‖), e]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- The round trip is `K`-Lipschitz for chords. -/
theorem chord_lip {K : ℝ} (hK : 1 ≤ K) {x z y : V} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    ‖dec y (enc K y x) - dec y (enc K y z)‖ ≤ K * ‖x - z‖ := by
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have nx := norm_dec hy (v := enc K y x) (by rw [enc, inner_smul_right, inner_comp hy, mul_zero])
  have nz := norm_dec hy (v := enc K y z) (by rw [enc, inner_smul_right, inner_comp hy, mul_zero])
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, @norm_sub_sq_real, @norm_sub_sq_real,
    nx, nz, hx, hz]
  have ix : ⟪x, z⟫ = Real.cos (angle x y) * Real.cos (angle z y) +
      ⟪x - ⟪y, x⟫ • y, z - ⟪y, z⟫ • y⟫ := by
    rw [← inner_eq_cos hx hy, ← inner_eq_cos hz hy]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, real_inner_comm y x, real_inner_comm y z]
    simp
  have ox := inner_comp (x := x) hy
  have oz := inner_comp (x := z) hy
  have bx := norm_comp hx hy
  have bz := norm_comp hz hy
  rw [dec_enc hK hx hy, dec_enc hK hz hy, ix]
  set t := angle x y
  set t' := angle z y
  set w := x - ⟪y, x⟫ • y
  set w' := z - ⟪y, z⟫ • y
  have ox' : ⟪w, y⟫ = 0 := by rw [real_inner_comm]; exact ox
  have t0 : 0 ≤ t := angle_nonneg x y
  have t1 : t ≤ Real.pi := angle_le_pi x y
  have t0' : 0 ≤ t' := angle_nonneg z y
  have t1' : t' ≤ Real.pi := angle_le_pi z y
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi t0 t1
  have s0' := Real.sin_nonneg_of_nonneg_of_le_pi t0' t1'
  have lam : ∀ u, 0 ≤ u → u ≤ Real.pi →
      Real.sin (rad K u) / Real.sin u * Real.sin u = Real.sin (rad K u) ∧
      0 ≤ Real.sin (rad K u) / Real.sin u ∧ Real.sin (rad K u) / Real.sin u ≤ K := by
    intro u h0 h1
    have a := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    have b := Real.sin_nonneg_of_nonneg_of_le_pi (rad_nonneg (K := K) h0) (rad_le hK0 h0 h1)
    refine ⟨?_, div_nonneg b a, div_le_of_le_mul₀ a hK0 (sin_rad_le hK h0 h1)⟩
    rcases eq_or_ne (Real.sin u) 0 with h | h
    · rw [rad_of_sin_eq_zero hK h0 h1 h]; simp
    · field_simp
  obtain ⟨l1, l2, l3⟩ := lam t t0 t1
  obtain ⟨m1, m2, m3⟩ := lam t' t0' t1'
  set l := Real.sin (rad K t) / Real.sin t
  set m := Real.sin (rad K t') / Real.sin t'
  have cs : ⟪w, w'⟫ ≤ Real.sin t * Real.sin t' := by
    rw [← bx, ← bz]; exact real_inner_le_norm w w'
  have base := one_sub_cos_le hK (rad_lip hK t t')
    (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]
        constructor <;> linarith [rad_nonneg (K := K) t0, rad_nonneg (K := K) t0',
          rad_le hK0 t0 t1, rad_le hK0 t0' t1'])
  have lm : l * m ≤ K ^ 2 := by rw [sq]; exact mul_le_mul l3 m3 m2 hK0
  have q := mul_le_mul_of_nonneg_right lm (sub_nonneg.2 cs)
  have expand : ⟪Real.cos (rad K t) • y + l • w, Real.cos (rad K t') • y + m • w'⟫ =
      Real.cos (rad K t) * Real.cos (rad K t') + l * m * ⟪w, w'⟫ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, ox', oz]
    simp; ring
  rw [expand]
  rw [Real.cos_sub, Real.cos_sub, ← l1, ← m1] at base
  nlinarith [base, q]

/-- The error of the round trip is exactly the floor. -/
theorem error_eq {K : ℝ} (hK : 1 ≤ K) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle (dec y (enc K y x)) x = max 0 (Real.pi - (K + 1) * angle x y) := by
  have nx := norm_dec hy (v := enc K y x) (by rw [enc, inner_smul_right, inner_comp hy, mul_zero])
  have t0 := angle_nonneg x y
  have t1 := angle_le_pi x y
  have ox := inner_comp (x := x) hy
  have bx := norm_comp hx hy
  have wx : ⟪x - ⟪y, x⟫ • y, x⟫ = Real.sin (angle x y) ^ 2 := by
    rw [← bx, ← real_inner_self_eq_norm_sq, inner_sub_right (x - ⟪y, x⟫ • y) x, inner_smul_right,
      real_inner_comm y (x - ⟪y, x⟫ • y), ox, mul_zero, sub_zero]
  have key : ⟪dec y (enc K y x), x⟫ = Real.cos (rad K (angle x y) - angle x y) := by
    rw [dec_enc hK hx hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, wx,
      real_inner_comm x y, inner_eq_cos hx hy, Real.cos_sub]
    rcases eq_or_ne (Real.sin (angle x y)) 0 with h | h
    · rw [h]; simp
    · field_simp
  have e : max 0 (Real.pi - (K + 1) * angle x y) = rad K (angle x y) - angle x y := by
    rw [rad, ← max_sub_sub_right]; congr 1 <;> ring
  rw [e, angle, key, nx, hx]
  simpa using Real.arccos_cos (x := rad K (angle x y) - angle x y)
    (by linarith [le_max_left (angle x y) (Real.pi - K * angle x y),
      show rad K (angle x y) = max (angle x y) (Real.pi - K * angle x y) from rfl])
    (by linarith [rad_le (by linarith : (0 : ℝ) ≤ K) t0 t1])

theorem continuous_enc {K : ℝ} (hK : 1 ≤ K) {y : V} (hy : ‖y‖ = 1) :
    Continuous fun x : sphere (0 : V) 1 => enc K y (x : V) := by
  have n1 : ∀ x : sphere (0 : V) 1, ‖(x : V)‖ = 1 := fun x => by simp
  have ha : Continuous fun x : sphere (0 : V) 1 => angle (x : V) y := by
    have : (fun x : sphere (0 : V) 1 => angle (x : V) y) =
        fun x : sphere (0 : V) 1 => Real.arccos ⟪(x : V), y⟫ := by
      funext x; rw [angle, n1, hy]; simp
    rw [this]; fun_prop
  have hr : Continuous fun x : sphere (0 : V) 1 => Real.pi - rad K (angle (x : V) y) := by
    unfold rad; fun_prop
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : Real.sin (angle (x : V) y) = 0
  · have e0 : enc K y (x : V) = 0 := by simp [enc, h]
    have z0 : Real.pi - rad K (angle (x : V) y) = 0 := by
      rw [← norm_enc hK (n1 x) hy, e0, norm_zero]
    rw [ContinuousAt, e0, tendsto_zero_iff_norm_tendsto_zero]
    have := hr.tendsto x
    rw [z0] at this
    exact this.congr fun u => (norm_enc hK (n1 u) hy).symm
  · unfold enc
    refine ContinuousAt.smul (hr.continuousAt.div (Real.continuous_sin.comp ha).continuousAt h) ?_
    fun_prop

theorem continuous_dec (y : V) : Continuous (dec y) := by
  unfold dec
  have := Real.continuous_sinc
  fun_prop

/-- **Sharpness on unit spheres.** The latent space is the hyperplane orthogonal to `y`. -/
theorem sphere_attained_hyperplane {K : ℝ} (hK : 1 ≤ K) (y : sphere (0 : V) 1) :
    ∃ (E : C(sphere (0 : V) 1, (ℝ ∙ (y : V))ᗮ)) (D : C((ℝ ∙ (y : V))ᗮ, sphere (0 : V) 1)),
      (∀ x z, angle (D (E x) : V) (D (E z)) ≤ K * angle (x : V) z) ∧
      ∀ z, angle (D (E z) : V) z = max 0 (Real.pi - (K + 1) * angle (z : V) y) := by
  have n1 : ∀ x : sphere (0 : V) 1, ‖(x : V)‖ = 1 := fun x => by simp
  have hy := n1 y
  have hE : ∀ x : V, enc K (y : V) x ∈ (ℝ ∙ (y : V))ᗮ := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, enc, inner_smul_right, inner_comp hy,
      mul_zero]
  have hD : ∀ v : (ℝ ∙ (y : V))ᗮ, dec (y : V) (v : V) ∈ sphere (0 : V) 1 := fun v => by
    simpa using norm_dec hy (Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2)
  refine ⟨⟨fun x => ⟨enc K (y : V) (x : V), hE x⟩, (continuous_enc hK hy).subtype_mk _⟩,
    ⟨fun v => ⟨dec (y : V) (v : V), hD v⟩,
      ((continuous_dec (y : V)).comp continuous_subtype_val).subtype_mk _⟩,
    fun x z => ?_, fun z => error_eq hK (n1 z) hy⟩
  exact angle_lip_of_chord (f := fun x => dec (y : V) (enc K (y : V) x))
    (fun x _ => norm_dec hy (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hE x))) hK
    (fun x z hx hz => chord_lip hK hx hz hy) (n1 x) (n1 z)

/-- **Sharpness on `S^m`, latent space `ℝ^m`.** -/
theorem sphere_attained (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ (E : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, EuclideanSpace ℝ (Fin m)))
      (D : C(EuclideanSpace ℝ (Fin m), sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)),
      (∀ x z, angle (D (E x) : EuclideanSpace ℝ (Fin (m + 1))) (D (E z)) ≤
        K * angle (x : EuclideanSpace ℝ (Fin (m + 1))) z) ∧
      ∀ z, angle (D (E z) : EuclideanSpace ℝ (Fin (m + 1))) z =
        max 0 (Real.pi - (K + 1) * angle (z : EuclideanSpace ℝ (Fin (m + 1))) y) := by
  obtain ⟨E, D, h1, h2⟩ := sphere_attained_hyperplane hK y
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  have hy0 : (y : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := fun h => by
    have : ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by simp
    simp [h] at this
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m hy0).repr
  refine ⟨⟨fun x => L (E x), L.continuous.comp E.continuous⟩,
    ⟨fun v => D (L.symm v), D.continuous.comp L.symm.continuous⟩, ?_, ?_⟩
  · intro x z; simpa using h1 x z
  · intro z; simpa using h2 z

end Latent
