import Mathlib

open Finset SimpleGraph Polynomial

def wilsonSrc : Fin 4 → Fin 5 := ![0, 1, 1, 3]

def wilsonTgt : Fin 4 → Fin 5 := ![1, 2, 3, 4]

def wilsonTotals : Fin 4 → ℕ := ![5, 2, 2, 2]

def wilsonOut (v : Fin 5) := univ.filter (fun e => wilsonSrc e = v)

def wilsonIn (v : Fin 5) := univ.filter (fun e => wilsonTgt e = v)

def wilsonDegree (v : Fin 5) := (wilsonOut v).card + (wilsonIn v).card

def wilsonExtra (v : Fin 5) : ℕ := if v = 4 then 1 else 0

def wilsonExponent (n k : Fin 4 → ℕ) (v : Fin 5) : ℕ :=
  2 * wilsonExtra v + (∑ e ∈ wilsonOut v, k e) + (∑ e ∈ wilsonIn v, (n e - k e))

def wilsonEndpoint {K : Type*} [DivisionRing K] (a : ℕ) : K :=
  (Nat.factorial (2 * a) : K) /
    ((Nat.factorial (a - 1) : K) * (Nat.factorial a : K))

def wilsonVertex {K : Type*} [DivisionRing K] (v : Fin 5) (a : ℕ) : K :=
  (Nat.factorial (a - 1) : K) / (Nat.factorial (a + 2 - (wilsonDegree v + wilsonExtra v)) : K)

def wilsonWeight {K : Type*} [Field K] (n k : Fin 4 → ℕ) : K :=
  wilsonEndpoint 2 *
    (∏ e : Fin 4, (Nat.choose (2 * n e) (2 * k e) : K) *
      wilsonEndpoint (k e) * wilsonEndpoint (n e - k e)) *
    (∏ v : Fin 5, wilsonVertex v (wilsonExponent n k v))

def wilsonTerms {K : Type*} [Field K] (x y : K) (n : Fin 4 → ℕ) : K :=
  ∑ k ∈ Fintype.piFinset (fun e => Icc 1 (n e - 1)),
    wilsonWeight n k * x ^ wilsonExponent n k 4 *
      (∏ v ∈ univ.erase 4, (x ^ wilsonExponent n k v + (-1 : K) ^ wilsonDegree v * y ^ wilsonExponent n k v))

def wilsonEval {K : Type*} [Field K] (x y : K) : K :=
  ∑ perm : Equiv.Perm (Fin 4), wilsonTerms x y (fun e => wilsonTotals (perm e))

def wilsonAt (i : Fin 4) (t : ℕ) : Fin 4 → ℕ := fun e => if e = i then t else 1

def wilsonN (i : Fin 4) : Fin 4 → ℕ := fun e => if e = i then 5 else 2

theorem wilsonTotals_apply (i : Fin 4) : wilsonTotals i = if i = 0 then 5 else 2 := by
  fin_cases i <;> decide

theorem wilsonPi (i : Fin 4) :
    Fintype.piFinset (fun e => Icc 1 (wilsonN i e - 1)) = (Icc 1 4).image (wilsonAt i) := by
  ext k
  simp only [Fintype.mem_piFinset, mem_image, mem_Icc]
  constructor
  · intro hk
    refine ⟨k i, by simpa [wilsonN] using hk i, ?_⟩
    funext e
    by_cases he : e = i
    · simp [wilsonAt, he]
    · have hk' := hk e
      simp [wilsonN, he] at hk'
      have hke : k e = 1 := by omega
      simp [wilsonAt, he, hke]
  · rintro ⟨j, hj, rfl⟩ e
    by_cases he : e = i <;> simp [wilsonN, wilsonAt, he, hj]

theorem wilsonEval_finite {K : Type*} [Field K] (x y : K) :
    wilsonEval x y =
      6 * ∑ i : Fin 4, ∑ j ∈ Icc 1 4,
        wilsonWeight (wilsonN i) (wilsonAt i j) *
          x ^ wilsonExponent (wilsonN i) (wilsonAt i j) 4 *
            (∏ v ∈ univ.erase 4, (x ^ wilsonExponent (wilsonN i) (wilsonAt i j) v +
               (-1 : K) ^ wilsonDegree v * y ^ wilsonExponent (wilsonN i) (wilsonAt i j) v)) := by
  classical
  unfold wilsonEval
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 4)))]
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  have hn (i : Fin 4) (p : Equiv.Perm (Fin 3)) :
      (fun e => wilsonTotals ((Equiv.inv (Equiv.Perm (Fin 4)) (Equiv.Perm.decomposeFin.symm (i, p))) e)) = wilsonN i := by
    funext e
    change wilsonTotals ((Equiv.Perm.decomposeFin.symm (i, p)).symm e) = wilsonN i e
    simp only [wilsonTotals_apply, wilsonN, Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero]
  simp_rw [hn, wilsonTerms, wilsonPi]
  have hinj (i : Fin 4) : Function.Injective (wilsonAt i) := by
    intro a b hab
    simpa [wilsonAt] using congrFun hab i
  simp_rw [sum_image (hinj _).injOn]
  simp [Fintype.card_perm, Finset.mul_sum, nsmul_eq_mul]
  norm_num [Nat.factorial]
