import WilsonComputation
import Laguerre

open Finset Polynomial

private noncomputable def wilsonTerm (x y : ℂ) (i : Fin 4) (j : ℕ) : ℂ :=
  let n := wilsonN i
  let k := wilsonAt i j
  wilsonWeight n k * x ^ wilsonExponent n k 4 *
    ∏ v ∈ (univ : Finset (Fin 5)).erase 4,
      (x ^ wilsonExponent n k v + (-1 : ℂ) ^ wilsonDegree v * y ^ wilsonExponent n k v)

private theorem wilson_vertices : (univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
private theorem wilson_degree_values (v : Fin 5) : wilsonDegree v = ![1, 3, 1, 2, 1] v := by
  fin_cases v <;> decide

private theorem wilson_term_0_1 (x y : ℂ) : wilsonTerm x y 0 1 =
    174182400 * x^3 * ((x^1 - y^1) * (x^6 - y^6) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 0) (wilsonAt 0 1) v = ![1, 6, 1, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 0) (wilsonAt 0 1) : ℂ) = 174182400 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_0_2 (x y : ℂ) : wilsonTerm x y 0 2 =
    348364800 * x^3 * ((x^2 - y^2) * (x^5 - y^5) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 0) (wilsonAt 0 2) v = ![2, 5, 1, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 0) (wilsonAt 0 2) : ℂ) = 348364800 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_0_3 (x y : ℂ) : wilsonTerm x y 0 3 =
    174182400 * x^3 * ((x^3 - y^3) * (x^4 - y^4) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 0) (wilsonAt 0 3) v = ![3, 4, 1, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 0) (wilsonAt 0 3) : ℂ) = 174182400 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_0_4 (x y : ℂ) : wilsonTerm x y 0 4 =
    17418240 * x^3 * ((x^4 - y^4) * (x^3 - y^3) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 0) (wilsonAt 0 4) v = ![4, 3, 1, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 0) (wilsonAt 0 4) : ℂ) = 17418240 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_1_1 (x y : ℂ) : wilsonTerm x y 1 1 =
    17418240 * x^3 * ((x^1 - y^1) * (x^3 - y^3) *
      (x^4 - y^4) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 1) (wilsonAt 1 1) v = ![1, 3, 4, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 1) (wilsonAt 1 1) : ℂ) = 17418240 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_1_2 (x y : ℂ) : wilsonTerm x y 1 2 =
    174182400 * x^3 * ((x^1 - y^1) * (x^4 - y^4) *
      (x^3 - y^3) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 1) (wilsonAt 1 2) v = ![1, 4, 3, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 1) (wilsonAt 1 2) : ℂ) = 174182400 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_1_3 (x y : ℂ) : wilsonTerm x y 1 3 =
    348364800 * x^3 * ((x^1 - y^1) * (x^5 - y^5) *
      (x^2 - y^2) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 1) (wilsonAt 1 3) v = ![1, 5, 2, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 1) (wilsonAt 1 3) : ℂ) = 348364800 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_1_4 (x y : ℂ) : wilsonTerm x y 1 4 =
    174182400 * x^3 * ((x^1 - y^1) * (x^6 - y^6) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 1) (wilsonAt 1 4) v = ![1, 6, 1, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 1) (wilsonAt 1 4) : ℂ) = 174182400 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_2_1 (x y : ℂ) : wilsonTerm x y 2 1 =
    69672960 * x^3 * ((x^1 - y^1) * (x^3 - y^3) *
      (x^1 - y^1) * (x^5 + y^5)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 2) (wilsonAt 2 1) v = ![1, 3, 1, 5, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 2) (wilsonAt 2 1) : ℂ) = 69672960 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_2_2 (x y : ℂ) : wilsonTerm x y 2 2 =
    522547200 * x^3 * ((x^1 - y^1) * (x^4 - y^4) *
      (x^1 - y^1) * (x^4 + y^4)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 2) (wilsonAt 2 2) v = ![1, 4, 1, 4, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 2) (wilsonAt 2 2) : ℂ) = 522547200 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_2_3 (x y : ℂ) : wilsonTerm x y 2 3 =
    696729600 * x^3 * ((x^1 - y^1) * (x^5 - y^5) *
      (x^1 - y^1) * (x^3 + y^3)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 2) (wilsonAt 2 3) v = ![1, 5, 1, 3, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 2) (wilsonAt 2 3) : ℂ) = 696729600 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_2_4 (x y : ℂ) : wilsonTerm x y 2 4 =
    174182400 * x^3 * ((x^1 - y^1) * (x^6 - y^6) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 2) (wilsonAt 2 4) v = ![1, 6, 1, 2, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 2) (wilsonAt 2 4) : ℂ) = 174182400 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_3_1 (x y : ℂ) : wilsonTerm x y 3 1 =
    87091200 * x^6 * ((x^1 - y^1) * (x^3 - y^3) *
      (x^1 - y^1) * (x^2 + y^2)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 3) (wilsonAt 3 1) v = ![1, 3, 1, 2, 6] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 3) (wilsonAt 3 1) : ℂ) = 87091200 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_3_2 (x y : ℂ) : wilsonTerm x y 3 2 =
    418037760 * x^5 * ((x^1 - y^1) * (x^3 - y^3) *
      (x^1 - y^1) * (x^3 + y^3)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 3) (wilsonAt 3 2) v = ![1, 3, 1, 3, 5] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 3) (wilsonAt 3 2) : ℂ) = 418037760 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_3_3 (x y : ℂ) : wilsonTerm x y 3 3 =
    391910400 * x^4 * ((x^1 - y^1) * (x^3 - y^3) *
      (x^1 - y^1) * (x^4 + y^4)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 3) (wilsonAt 3 3) v = ![1, 3, 1, 4, 4] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 3) (wilsonAt 3 3) : ℂ) = 391910400 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_term_3_4 (x y : ℂ) : wilsonTerm x y 3 4 =
    69672960 * x^3 * ((x^1 - y^1) * (x^3 - y^3) *
      (x^1 - y^1) * (x^5 + y^5)) := by
  have he (v : Fin 5) : wilsonExponent (wilsonN 3) (wilsonAt 3 4) v = ![1, 3, 1, 5, 3] v := by
    fin_cases v <;> decide
  have hw : (wilsonWeight (wilsonN 3) (wilsonAt 3 4) : ℂ) = 69672960 := by
    rw [wilsonWeight, Fin.prod_univ_four, Fin.prod_univ_five]
    simp only [wilsonVertex, wilson_degree_values, he]
    norm_num [wilsonEndpoint, wilsonExtra, wilsonN, wilsonAt, Nat.factorial, Nat.choose]
  unfold wilsonTerm
  simp only [hw, he, wilson_degree_values, wilson_vertices]
  norm_num [Finset.prod_insert]
  ring_nf
  simp

private theorem wilson_eval_cases (z : ℂ) :
    wilsonEval 1 z - wilsonEval z 1 =
      (z - 1) ^ 3 *
        (-23148840960 * z^10 - 29628426240 * z^9 - 42065049600 * z^8 - 66781532160 * z^7 -
         77964042240 * z^6 - 82039910400 * z^5 - 77964042240 * z^4 - 66781532160 * z^3 -
         42065049600 * z^2 - 29628426240 * z - 23148840960) := by
  have hI : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have ho (x y : ℂ) : wilsonEval x y = 6 * ∑ i : Fin 4, ∑ j ∈ Icc 1 4, wilsonTerm x y i j :=
    wilsonEval_finite x y
  rw [ho, ho, hI]
  norm_num [Fin.sum_univ_four, Finset.sum_insert,
    wilson_term_0_1, wilson_term_0_2, wilson_term_0_3, wilson_term_0_4,
    wilson_term_1_1, wilson_term_1_2, wilson_term_1_3, wilson_term_1_4,
    wilson_term_2_1, wilson_term_2_2, wilson_term_2_3, wilson_term_2_4,
    wilson_term_3_1, wilson_term_3_2, wilson_term_3_3, wilson_term_3_4]
  ring

theorem wilson_eval_factor (z : ℂ) (hz : z ≠ 0) :
    wilsonEval 1 z - wilsonEval z 1 =
      -52254720 * (z - 1)^3 * z^5 * (wilsonTracePoly.map Complex.ofRealHom).eval (z + z⁻¹) := by
  rw [wilson_eval_cases]
  simp [wilsonTracePoly]
  field_simp
  ring
