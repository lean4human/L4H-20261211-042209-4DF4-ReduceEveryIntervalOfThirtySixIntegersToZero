import Target

private def Hickerson.step (S T : Multiset ℤ) : Prop :=
  ∃ (a b : ℤ) (rest : Multiset ℤ),
    S = (a ::ₘ b ::ₘ rest) ∧ T = (|a ^ 2 - b ^ 2| ::ₘ rest)

private theorem Hickerson.add_tail {S T : Multiset ℤ} (rest : Multiset ℤ)
    (h : Relation.ReflTransGen Hickerson.step S T) :
    Relation.ReflTransGen Hickerson.step (S + rest) (T + rest) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hstep hlast ih =>
    obtain ⟨a, b, remainder, hS, hT⟩ := hlast
    exact ih.tail ⟨a, b, remainder + rest, by simp [hS, Multiset.cons_add],
      by simp [hT, Multiset.cons_add]⟩

private inductive Hickerson.Tree where
  | leaf (offset : ℕ)
  | join (left right : Hickerson.Tree)

private def Hickerson.leaves : Hickerson.Tree → List ℕ
  | .leaf i => [i]
  | .join left right => Hickerson.leaves left ++ Hickerson.leaves right

private def Hickerson.value (n : ℤ) : Hickerson.Tree → ℤ
  | .leaf i => n + (i : ℤ)
  | .join left right => |Hickerson.value n left ^ 2 - Hickerson.value n right ^ 2|

private theorem Hickerson.reduce_tree (n : ℤ) (tree : Hickerson.Tree) :
    Relation.ReflTransGen Hickerson.step
      (↑(List.map (fun i : ℕ => n + (i : ℤ)) (Hickerson.leaves tree)) : Multiset ℤ)
      ({Hickerson.value n tree} : Multiset ℤ) := by
  induction tree with
  | leaf i => exact Relation.ReflTransGen.refl
  | join left right hleft hright =>
    let L : Multiset ℤ := ↑((Hickerson.leaves left).map (fun i : ℕ => n + (i : ℤ)))
    let R : Multiset ℤ := ↑((Hickerson.leaves right).map (fun i : ℕ => n + (i : ℤ)))
    let a := Hickerson.value n left
    let b := Hickerson.value n right
    have first : Relation.ReflTransGen Hickerson.step (L + R) ({a} + R) :=
      Hickerson.add_tail R hleft
    have second : Relation.ReflTransGen Hickerson.step ({a} + R) ({a} + {b}) := by
      simpa only [add_comm ({a} : Multiset ℤ)] using Hickerson.add_tail ({a} : Multiset ℤ) hright
    have last : Hickerson.step ({a} + {b}) {Hickerson.value n (.join left right)} := by
      refine ⟨a, b, 0, ?_, rfl⟩
      simp [Multiset.singleton_add]
    simpa only [Hickerson.leaves, List.map_append, ← Multiset.coe_add, L, R] using
      (first.trans second).tail last

private def Hickerson.pair (a b : ℕ) : Hickerson.Tree :=
  .join (.leaf a) (.leaf b)

private def Hickerson.blockA : Hickerson.Tree :=
  .join (.join (Hickerson.pair 8 27) (Hickerson.pair 10 25))
    (.join (Hickerson.pair 0 35) (Hickerson.pair 1 34))

private def Hickerson.blockB : Hickerson.Tree :=
  .join (.join (Hickerson.pair 9 31) (Hickerson.pair 22 33))
    (.join (Hickerson.pair 2 13) (Hickerson.pair 4 26))

private def Hickerson.blockC : Hickerson.Tree :=
  .join (.join (Hickerson.pair 6 32) (Hickerson.pair 17 30))
    (.join (Hickerson.pair 3 29) (Hickerson.pair 5 18))

private def Hickerson.blockD : Hickerson.Tree :=
  .join (.join (Hickerson.pair 11 12) (Hickerson.pair 14 15)) (Hickerson.pair 7 19)

private def Hickerson.blockE : Hickerson.Tree :=
  .join (.join (Hickerson.pair 20 21) (Hickerson.pair 23 24)) (Hickerson.pair 16 28)

private def Hickerson.certificate : Hickerson.Tree :=
  .join (.join Hickerson.blockA Hickerson.blockB)
    (.join Hickerson.blockC (.join Hickerson.blockD Hickerson.blockE))

private theorem Hickerson.certificate_value (n : ℤ) :
    Hickerson.value n Hickerson.certificate = 0 := by
  have a : Hickerson.value n Hickerson.blockA = 0 := by
    simp only [Hickerson.blockA, Hickerson.pair, Hickerson.value, sq_abs, abs_eq_zero]
    ring
  have b : Hickerson.value n Hickerson.blockB = 0 := by
    simp only [Hickerson.blockB, Hickerson.pair, Hickerson.value, sq_abs, abs_eq_zero]
    ring
  have c : Hickerson.value n Hickerson.blockC = 0 := by
    simp only [Hickerson.blockC, Hickerson.pair, Hickerson.value, sq_abs, abs_eq_zero]
    ring
  have d : Hickerson.value n Hickerson.blockD = 0 := by
    simp only [Hickerson.blockD, Hickerson.pair, Hickerson.value, sq_abs, abs_eq_zero]
    ring
  have e : Hickerson.value n Hickerson.blockE = 0 := by
    simp only [Hickerson.blockE, Hickerson.pair, Hickerson.value, sq_abs, abs_eq_zero]
    ring
  simp [Hickerson.certificate, Hickerson.value, a, b, c, d, e]

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro n
  have perm : (List.range 36).Perm (Hickerson.leaves Hickerson.certificate) := by
    decide +kernel
  have hleaves := Multiset.coe_eq_coe.mpr (perm.map (fun i : ℕ => n + (i : ℤ)))
  change Relation.ReflTransGen Hickerson.step
    (↑((List.range 36).map (fun i : ℕ => n + (i : ℤ))) : Multiset ℤ) {0}
  rw [hleaves, ← Hickerson.certificate_value n]
  exact Hickerson.reduce_tree n Hickerson.certificate
