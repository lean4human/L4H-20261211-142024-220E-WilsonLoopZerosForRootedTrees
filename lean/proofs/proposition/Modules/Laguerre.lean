import Mathlib

open Polynomial

private theorem laguerre_mul_linear (p : Polynomial ℝ) (a x : ℝ) :
    let q := (X - C a) * p
    q.derivative.eval x ^ 2 - q.eval x * q.derivative.derivative.eval x =
      (x - a) ^ 2 * (p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x) +
        p.eval x ^ 2 := by
  simp [derivative_mul, eval_mul]
  ring

theorem laguerre_of_splits (p : Polynomial ℝ) (hp : p.Splits) (x : ℝ) :
    0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x := by
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hp
  let c := p.leadingCoeff
  change p = C c * (s.map (fun a => X - C a)).prod at hs
  rw [hs]
  clear hs hp
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, laguerre_mul_linear]
    positivity

noncomputable def wilsonTracePoly : Polynomial ℝ :=
  443 * X ^ 5 + 567 * X ^ 4 - 1410 * X ^ 3 - 990 * X ^ 2 + 1292 * X + 148

theorem wilsonTrace_nonreal :
    ∃ u : ℂ, (wilsonTracePoly.map Complex.ofRealHom).IsRoot u ∧ u.im ≠ 0 := by
  by_contra h
  push Not at h
  have hh := (IsAlgClosed.splits (wilsonTracePoly.map Complex.ofRealHom)).of_splits_map_of_injective
    Complex.ofReal_injective (by
      intro u hu
      have hz : (wilsonTracePoly.map Complex.ofRealHom).IsRoot u := isRoot_of_mem_roots hu
      exact ⟨u.re, Complex.ext rfl (h u hz).symm⟩)
  have hh' := laguerre_of_splits wilsonTracePoly hh 1
  norm_num [wilsonTracePoly, derivative_add, derivative_sub, derivative_mul,
    derivative_X_pow, eval_mul] at hh'

theorem wilsonTrace_lift (u : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = u := by
  let p : Polynomial ℂ := X ^ 2 - C u * X + 1
  have hdeg : p.degree ≠ 0 := by
    intro he
    have hcoeff : p.coeff 2 = 1 := by
      dsimp [p]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
      norm_num
    have hz : p.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [he]; decide)
    rw [hz] at hcoeff
    exact zero_ne_one hcoeff
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
  have hz' : z ^ 2 - u * z + 1 = 0 := by simpa [p, IsRoot] using hz
  have hne : z ≠ 0 := by
    intro he
    simp [he] at hz'
  refine ⟨z, hne, ?_⟩
  apply (mul_right_cancel₀ hne)
  calc
    (z + z⁻¹) * z = z ^ 2 + 1 := by rw [add_mul, inv_mul_cancel₀ hne, pow_two]
    _ = u * z := by linear_combination hz'

theorem wilsonTrace_off_circle :
    ∃ z : ℂ, z ≠ 0 ∧ (wilsonTracePoly.map Complex.ofRealHom).IsRoot (z + z⁻¹) ∧ ‖z‖ ≠ 1 := by
  obtain ⟨u, hu, him⟩ := wilsonTrace_nonreal
  obtain ⟨z, hz, he⟩ := wilsonTrace_lift u
  refine ⟨z, hz, he ▸ hu, ?_⟩
  intro hnorm
  apply him
  rw [← he, Complex.inv_eq_conj hnorm]
  simp
