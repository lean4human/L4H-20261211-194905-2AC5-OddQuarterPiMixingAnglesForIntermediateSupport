import Target

private def Mix.zero : Fin 2 → Bool := ![false, false]
private def Mix.one : Fin 2 → Bool := ![false, true]
private def Mix.two : Fin 2 → Bool := ![true, false]
private def Mix.three : Fin 2 → Bool := ![true, true]

private def Mix.support : Finset (Fin 2 → Bool) := {Mix.one, Mix.two, Mix.three}

private noncomputable def Mix.a : ℂ := ⟨-(Real.sqrt 2 * Real.sqrt 3) / 18, 2 * Real.sqrt 3 / 9⟩
private noncomputable def Mix.b : ℂ := ⟨-(2 : ℝ) / 3, Real.sqrt 2 / 3⟩
private noncomputable def Mix.amplitude (t : Fin 2 → Bool) : ℂ :=
  if t = Mix.three then Mix.b else Mix.a

private def Mix.dist (t l : Fin 2 → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 2 => t i ≠ l i)).card

private theorem Mix.amp_sq : ‖Mix.a‖ ^ 2 = 1 / 6 ∧ ‖Mix.b‖ ^ 2 = 2 / 3 := by
  have hx : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hy : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [Complex.sq_norm, Complex.normSq_apply, Mix.a, Mix.b]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg (Real.sqrt 2)) (sq_nonneg (Real.sqrt 3)),
    congrArg (fun r : ℝ => r * Real.sqrt 3 ^ 2) hx]

private theorem Mix.cases (l : Fin 2 → Bool) :
    l = Mix.zero ∨ l = Mix.one ∨ l = Mix.two ∨ l = Mix.three := by
  cases h0 : l 0 <;> cases h1 : l 1
  · left
    funext i
    fin_cases i <;> assumption
  · right; left
    funext i
    fin_cases i <;> assumption
  · right; right; left
    funext i
    fin_cases i <;> assumption
  · right; right; right
    funext i
    fin_cases i <;> assumption

private theorem Mix.sum_three {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ t ∈ Mix.support, f t = f Mix.one + f Mix.two + f Mix.three := by
  have h12 : Mix.one ≠ Mix.two := by decide
  have h13 : Mix.one ≠ Mix.three := by decide
  have h23 : Mix.two ≠ Mix.three := by decide
  simp [Mix.support, h12, h13, h23, add_assoc]

private theorem Mix.pointwise (l : Fin 2 → Bool) :
    Real.cos (Real.pi / 6) ^ 2 *
      ‖∑ t ∈ Mix.support, (-Complex.I * Complex.ofReal (Real.tan (Real.pi / 6))) ^
        Mix.dist t l * Mix.amplitude t‖ = (Real.sqrt ((2 : ℝ) ^ 2))⁻¹ := by
  have hx : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hy : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht : Real.tan (Real.pi / 6) = Real.sqrt 3 / 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hp : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    field_simp
    nlinarith
  have hc : Real.cos (Real.pi / 6) ^ 2 = (3 : ℝ) / 4 := by
    rw [Real.cos_pi_div_six, div_pow, hy]
    norm_num
  have hs : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
  rw [hc, hs]
  rw [Mix.sum_three]
  have h13 : Mix.one ≠ Mix.three := by decide
  have h23 : Mix.two ≠ Mix.three := by decide
  have h3 : Mix.amplitude Mix.three = Mix.b := by simp [Mix.amplitude]
  rw [h3]
  simp only [Mix.amplitude, ite_eq_right h13, ite_eq_right h23, ht]
  have d10 : Mix.dist Mix.one Mix.zero = 1 := by decide
  have d20 : Mix.dist Mix.two Mix.zero = 1 := by decide
  have d30 : Mix.dist Mix.three Mix.zero = 2 := by decide
  have d11 : Mix.dist Mix.one Mix.one = 0 := by decide
  have d21 : Mix.dist Mix.two Mix.one = 2 := by decide
  have d31 : Mix.dist Mix.three Mix.one = 1 := by decide
  have d12 : Mix.dist Mix.one Mix.two = 2 := by decide
  have d22 : Mix.dist Mix.two Mix.two = 0 := by decide
  have d32 : Mix.dist Mix.three Mix.two = 1 := by decide
  have d13 : Mix.dist Mix.one Mix.three = 1 := by decide
  have d23 : Mix.dist Mix.two Mix.three = 1 := by decide
  have d33 : Mix.dist Mix.three Mix.three = 0 := by decide
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Complex.sq_norm]
  have hy4 : Real.sqrt 3 ^ 4 = (9 : ℝ) := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hy]
    norm_num
  have hy6 : Real.sqrt 3 ^ 6 = (27 : ℝ) := by
    rw [show 6 = 2 * 3 by decide, pow_mul, hy]
    norm_num
  rcases Mix.cases l with rfl | rfl | rfl | rfl <;>
    simp only [d10, d20, d30, d11, d21, d31, d12, d22, d32, d13, d23, d33,
      Mix.a, Mix.b, pow_zero, one_mul, pow_one, pow_two, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    ring_nf <;> norm_num [hx, hy, hy4, hy6]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hs : Mix.support.card = 3 := by decide
  have hcos : Real.cos (Real.pi / 6) ≠ 0 := by
    rw [Real.cos_pi_div_six]
    positivity
  have hnonzero (t : Fin 2 → Bool) : Mix.amplitude t ≠ 0 := by
    intro ht
    have hz : ‖Mix.amplitude t‖ ^ 2 = 0 := by simp [ht]
    by_cases hb : t = Mix.three
    · simp only [Mix.amplitude, ite_eq_left hb, Mix.amp_sq.2] at hz
      norm_num at hz
    · simp only [Mix.amplitude, ite_eq_right hb, Mix.amp_sq.1] at hz
      norm_num at hz
  have hnormal : ∑ t ∈ Mix.support, ‖Mix.amplitude t‖ ^ 2 = 1 := by
    have h13 : Mix.one ≠ Mix.three := by decide
    have h23 : Mix.two ≠ Mix.three := by decide
    rw [Mix.sum_three]
    norm_num [Mix.amplitude, h13, h23, Mix.amp_sq.1, Mix.amp_sq.2]
  obtain ⟨k, hk⟩ := claim 2 Mix.support (Real.pi / 6) Mix.amplitude
    (by rw [hs]; decide) (by rw [hs]; decide) hcos (fun t _ => hnonzero t)
    hnormal Mix.pointwise
  dsimp only at hk
  by_cases h : 0 ≤ k
  · have hreal : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    have hprod := mul_nonneg Real.pi_pos.le hreal
    rcases hk with hk | hk | hk | hk <;> nlinarith [Real.pi_pos]
  · have hneg : k ≤ -1 := by omega
    have hreal : (k : ℝ) ≤ -1 := by exact_mod_cast hneg
    have hprod := mul_le_mul_of_nonneg_left hreal Real.pi_pos.le
    rcases hk with hk | hk | hk | hk <;> nlinarith [Real.pi_pos]
