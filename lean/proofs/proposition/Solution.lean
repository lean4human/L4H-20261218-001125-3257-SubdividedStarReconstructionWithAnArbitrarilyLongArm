-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum

open D5.S3.Combinatorics.Graph.DaillyReconstruction

-- Name the two definitions local to the frozen proposition.
private abbrev Repair.targetSpider (lengths : Fin 3 → ℕ) : SimpleGraph (Vertex lengths) :=
  { Adj := fun u v => match u, v with
      | none, none => False
      | none, some q => q.2.val = 0
      | some p, none => p.2.val = 0
      | some p, some q => p.1 = q.1 ∧
          (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
    symm := by
      constructor
      intro u v h
      cases u <;> cases v
      · exact h
      · exact h
      · exact h
      · exact ⟨h.1.symm, h.2.symm⟩
    loopless := by
      constructor
      intro u h
      obtain _ | ⟨a, j⟩ := u
      · exact h
      · change a = a ∧ (j.val + 1 = j.val ∨ j.val + 1 = j.val) at h
        omega }

private noncomputable abbrev Repair.targetCompositions {V Symbol : Type} [Fintype V]
    (G : SimpleGraph V) (label : V → Symbol) : Multiset (Symbol → ℕ) := by
  classical
  exact (Finset.univ.filter (fun U : Finset V => (G.induce (U : Set V)).Connected)).val.map
    (fun U symbol => U.sum (fun v => if label v = symbol then 1 else 0))

private theorem Repair.targetSpider_eq (lengths : Fin 3 → ℕ) :
    Repair.targetSpider lengths = spider lengths := by
  apply SimpleGraph.adj_inj.mp
  funext u v
  cases u <;> cases v <;> rfl

-- Compare the counts with the vertex type and its enumeration held abstract.
private theorem Repair.targetCompositions_eq {V Symbol : Type} [Fintype V]
    (G : SimpleGraph V) (label : V → Symbol) :
    Repair.targetCompositions G label = compositionMultiset G label := by
  rfl

private theorem Repair.reconstruct {V Symbol : Type} [Fintype V]
    {G H : SimpleGraph V} (sameGraph : G = H)
    (injective : Function.Injective (compositionMultiset (Symbol := Symbol) H))
    (label₁ label₂ : V → Symbol)
    (equalCompositions : Repair.targetCompositions G label₁ = Repair.targetCompositions G label₂) :
    ∃ e : SimpleGraph.Iso G G, ∀ v, label₁ v = label₂ (e v) := by
  subst H
  have equalUpstream : compositionMultiset G label₁ = compositionMultiset G label₂ := calc
    compositionMultiset G label₁ = Repair.targetCompositions G label₁ :=
      (Repair.targetCompositions_eq G label₁).symm
    _ = Repair.targetCompositions G label₂ := equalCompositions
    _ = compositionMultiset G label₂ := Repair.targetCompositions_eq G label₂
  have equalLabels : label₁ = label₂ := injective equalUpstream
  exact ⟨SimpleGraph.Iso.refl (G := G), fun v => congrFun equalLabels v⟩

private def Repair.Reconstructs (lengths : Fin 3 → ℕ) (q : ℕ) : Prop :=
  ∀ label₁ label₂ : Vertex lengths → Fin q,
    Repair.targetCompositions (Repair.targetSpider lengths) label₁ =
      Repair.targetCompositions (Repair.targetSpider lengths) label₂ →
    ∃ e : SimpleGraph.Iso (Repair.targetSpider lengths) (Repair.targetSpider lengths),
      ∀ v, label₁ v = label₂ (e v)

private theorem Repair.lengths_eq (m : ℕ) :
    daillyLengths m = (![1, 4, 20 * m + 7] : Fin 3 → ℕ) := rfl

private theorem Repair.dailly (m q : ℕ) : Repair.Reconstructs ![1, 4, 20 * m + 7] q := by
  have reconstructsUpstream : Repair.Reconstructs (daillyLengths m) q :=
    Repair.reconstruct (Symbol := Fin q) (Repair.targetSpider_eq (daillyLengths m))
      (dailly_compositionMultiset_injective (Symbol := Fin q) m)
  exact Eq.mp (congrArg (fun lengths => Repair.Reconstructs lengths q) (Repair.lengths_eq m))
    reconstructsUpstream

private theorem Repair.four_gt_one : 1 < (4 : ℕ) := by decide

private theorem Repair.longer (bound : ℕ) : bound < 20 * bound + 7 := by omega

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨4, Repair.four_gt_one, ?_⟩
  intro bound
  refine ⟨20 * bound + 7, Repair.longer bound, ?_⟩
  intro q _
  exact Repair.dailly bound q
