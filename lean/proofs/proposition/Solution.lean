-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum

open D5.S3.Combinatorics.Graph.DaillyReconstruction

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨4, by decide, ?_⟩
  intro bound
  refine ⟨20 * bound + 7, by omega, ?_⟩
  intro q _ label₁ label₂ equalCompositions
  -- The vertex type, adjacency and multiset definitions agree by reduction.
  change compositionMultiset (spider (daillyLengths bound)) label₁ =
    compositionMultiset (spider (daillyLengths bound)) label₂ at equalCompositions
  have equalLabels : label₁ = label₂ :=
    dailly_compositionMultiset_injective (Symbol := Fin q) bound equalCompositions
  exact ⟨SimpleGraph.Iso.refl (G := spider (daillyLengths bound)),
    fun v => congrFun equalLabels v⟩
