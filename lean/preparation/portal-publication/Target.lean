import Mathlib

def wishpool_target_prop : Prop :=
  let step : Multiset ℤ → Multiset ℤ → Prop :=
    fun S T =>
      ∃ (a b : ℤ) (rest : Multiset ℤ),
        S = (a ::ₘ b ::ₘ rest) ∧ T = (|a ^ 2 - b ^ 2| ::ₘ rest)
  ∀ n : ℤ,
    let interval : Multiset ℤ := ↑((List.range 36).map (fun i => n + (i : ℤ)))
    Relation.ReflTransGen step interval ({0} : Multiset ℤ)
