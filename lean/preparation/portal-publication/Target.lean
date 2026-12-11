import Mathlib

open scoped BigOperators
open SimpleGraph

def wishpool_target_prop : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (root : V),
    (∀ e : E, src e ≠ tgt e) →
    Function.Injective (fun e : E => s(src e, tgt e)) →
    (SimpleGraph.fromEdgeSet (Set.range fun e : E => s(src e, tgt e))).IsTree →
    0 < Fintype.card E →
    ∀ (totals : E → ℕ), (∀ e, 2 ≤ totals e) →
    ∀ insertion : ℕ, 1 ≤ insertion →
    let sourceEdges (v : V) := Finset.univ.filter (fun e : E => src e = v)
    let targetEdges (v : V) := Finset.univ.filter (fun e : E => tgt e = v)
    let degree (v : V) := (sourceEdges v).card + (targetEdges v).card
    let extraArity (v : V) : ℕ := if v = root then 1 else 0
    let endpointFactor (a : ℕ) : ℂ :=
      (Nat.factorial (2 * a) : ℂ) /
        ((Nat.factorial (a - 1) : ℂ) * (Nat.factorial a : ℂ))
    let wilsonCorrection (x y : ℂ) : ℂ :=
      ∑ perm : Equiv.Perm E,
        let n (e : E) := totals (perm e)
        ∑ k ∈ Fintype.piFinset (fun e : E => Finset.Icc 1 (n e - 1)),
          let exponent (v : V) :=
            insertion * extraArity v +
              (∑ e ∈ sourceEdges v, k e) +
              (∑ e ∈ targetEdges v, (n e - k e))
          let vertexFactor (v : V) : ℂ :=
            (Nat.factorial (exponent v - 1) : ℂ) /
              (Nat.factorial (exponent v + 2 - (degree v + extraArity v)) : ℂ)
          endpointFactor insertion *
            (∏ e : E, (Nat.choose (2 * n e) (2 * k e) : ℂ) *
              endpointFactor (k e) * endpointFactor (n e - k e)) *
            (∏ v : V, vertexFactor v) *
            x ^ (exponent root) *
            (∏ v ∈ Finset.univ.erase root,
              (x ^ (exponent v) + (-1 : ℂ) ^ (degree v) * y ^ (exponent v)))
    ∀ z : ℂ,
      (wilsonCorrection 1 z + wilsonCorrection z 1 = 0 ∨
        wilsonCorrection 1 z - wilsonCorrection z 1 = 0) → ‖z‖ = 1
