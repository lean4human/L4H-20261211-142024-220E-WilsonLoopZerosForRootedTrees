import Target
import WilsonGraph
import WilsonCoefficients

open Polynomial

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨z, hz, hroot, hoff⟩ := wilsonTrace_off_circle
  have htot : ∀ e : Fin 4, 2 ≤ wilsonTotals e := by
    intro e
    fin_cases e <;> decide
  have heq : wilsonEval (1 : ℂ) z = wilsonEval z 1 := by
    apply sub_eq_zero.mp
    rw [wilson_eval_factor z hz, hroot]
    ring
  apply hoff
  apply h (Fin 5) (Fin 4) wilsonSrc wilsonTgt 4
    wilson_edge_no_loop wilson_edge_inj wilsonTree (by decide) wilsonTotals htot 2 (by decide) z
  exact Or.inr (sub_eq_zero.mpr heq)
