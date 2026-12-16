import WilsonComputation

open SimpleGraph Finset

def wilsonGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet (Set.range fun e : Fin 4 => s(wilsonSrc e, wilsonTgt e))

theorem wilson_edge_no_loop (e : Fin 4) : wilsonSrc e ≠ wilsonTgt e := by
  fin_cases e <;> decide

theorem wilson_edge_inj : Function.Injective (fun e : Fin 4 => s(wilsonSrc e, wilsonTgt e)) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by revert h; decide)

theorem wilsonTree : wilsonGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have hadj (e : Fin 4) : wilsonGraph.Adj (wilsonSrc e) (wilsonTgt e) :=
      ⟨⟨e, rfl⟩, wilson_edge_no_loop e⟩
    have h01 : wilsonGraph.Adj 0 1 := hadj 0
    have h12 : wilsonGraph.Adj 1 2 := hadj 1
    have h13 : wilsonGraph.Adj 1 3 := hadj 2
    have h34 : wilsonGraph.Adj 3 4 := hadj 3
    have h (a : Fin 5) : wilsonGraph.Reachable a 1 := by
      fin_cases a
      · exact h01.reachable
      · exact Reachable.rfl
      · exact h12.symm.reachable
      · exact h13.symm.reachable
      · exact h34.symm.reachable.trans h13.symm.reachable
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  · have hedge :
        wilsonGraph.edgeSet = Set.range (fun e : Fin 4 => s(wilsonSrc e, wilsonTgt e)) := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [mem_edgeSet]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          obtain ⟨i, hi⟩ := h
          intro he
          subst b
          apply wilson_edge_no_loop i
          apply Sym2.mk_isDiag_iff.mp
          change s(wilsonSrc i, wilsonTgt i) = s(a, a) at hi
          rw [hi]
          exact Sym2.mk_isDiag_iff.mpr rfl
    rw [hedge, Nat.card_range_of_injective wilson_edge_inj]
    simp [Nat.card_eq_fintype_card]
