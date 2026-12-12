import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card

/-!
# Erdős 628 (Erdős–Lovász–Tihany), α ≤ 3 residual: exchange obstruction core

Exact labels: this file is a **conditional formulation / obstruction core only**.
It does NOT prove the (4,6) case for α(G) ≤ 3, and it does NOT audit or import
the external unrefereed (4,4)/(4,5) claims.  It formalises, from first
principles, the finite obstruction that any hypothetical residual
counterexample must satisfy:

* definitions byte-compatible in meaning with the external claim's
  `AlphaLe` / `HasClique` / `IsSplittable` (disjoint, not merely partition);
* partition additivity of colourability;
* subfamily exactness: in a 9-colouring of a non-8-colourable graph, the
  union of any `F` colour classes is not `(|F|-1)`-colourable;
* the two exchange obstructions for a non-(4,6)-splittable residual graph.
-/

namespace Erdos628Residual

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Independence number at most `α`. -/
def AlphaLe (G : SimpleGraph V) (α : ℕ) : Prop :=
  ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ α

/-- Contains a clique of size `k`. -/
def HasClique (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsNClique k S

/-- `(s,t)`-splittable: disjoint induced subgraphs, not `(s-1)`- resp.
`(t-1)`-colourable.  Disjointness (not partition) matches Erdős 628. -/
def IsSplittable (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ S T : Finset V, Disjoint S T ∧
    ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin (s - 1))) ∧
    ¬ Nonempty ((G.induce (T : Set V)).Coloring (Fin (t - 1)))

/-- The residual left by the external (unrefereed) reduction, stated
independently: 9-critical-type, `K₆`-free, `α ≤ 3`, order 18 or 19.
`IsVertexCritical` is unfolded here to avoid importing external code. -/
def IsResidual (G : SimpleGraph V) : Prop :=
  AlphaLe G 3 ∧ ¬ HasClique G 6 ∧
  ¬ Nonempty (G.Coloring (Fin 8)) ∧
  (∀ v : V, Nonempty ((G.induce ((Finset.univ.erase v : Finset V) : Set V)).Coloring (Fin 8))) ∧
  (Fintype.card V = 18 ∨ Fintype.card V = 19)

/-- Partition additivity: colourable parts give a colourable whole. -/
theorem colorable_add_of_partition {A : Finset V} {a b : ℕ}
    (cA : Nonempty ((G.induce (A : Set V)).Coloring (Fin a)))
    (cB : Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin b))) :
    Nonempty (G.Coloring (Fin (a + b))) := by
  rcases cA with ⟨cA⟩; rcases cB with ⟨cB⟩
  classical
  refine ⟨Coloring.mk (fun v =>
    if h : v ∈ A then Fin.castAdd b (cA ⟨v, h⟩)
    else Fin.natAdd a (cB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩)) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, dite_eq_left]
  · intro h
    have : cA ⟨x, hx⟩ = cA ⟨y, hy⟩ := by
      have := congrArg Fin.val h; exact Fin.ext (by simpa using this)
    exact cA.valid (show (G.induce (A:Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy) this
  · intro h
    have hlt : (Fin.castAdd b (cA ⟨x, hx⟩)).val < (Fin.natAdd a (cB ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩)).val := by
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      exact lt_of_lt_of_le (cA ⟨x, hx⟩).isLt (Nat.le_add_right a _)
    rw [h] at hlt; exact lt_irrefl _ hlt
  · intro h
    have hlt : (Fin.castAdd b (cA ⟨y, hy⟩)).val < (Fin.natAdd a (cB ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)).val := by
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      exact lt_of_lt_of_le (cA ⟨y, hy⟩).isLt (Nat.le_add_right a _)
    rw [← h] at hlt; exact lt_irrefl _ hlt
  · intro h
    have : cB ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ =
        cB ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ := by
      have := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel this)
    exact cB.valid (show (G.induce ((Finset.univ \ A:Finset V):Set V)).Adj ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ from hxy) this

omit [Fintype V] [DecidableEq V] in
/-- Colourability transports along equality of the number of colours. -/
theorem colorable_congr {m n : ℕ} (h : m = n)
    (c : Nonempty (G.Coloring (Fin m))) : Nonempty (G.Coloring (Fin n)) := by
  subst h; exact c

/-- The complement of a union of colour classes is colourable with the
remaining colours. -/
theorem colorable_compl_classes (c : G.Coloring (Fin 9)) (F : Finset (Fin 9)) :
    Nonempty ((G.induce ((Finset.univ \ Finset.univ.filter (fun v => c v ∈ F) :
      Finset V) : Set V)).Coloring (Fin (9 - F.card))) := by
  classical
  have hcard : Fintype.card {i : Fin 9 // i ∉ F} = 9 - F.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    exact Fintype.card_coe F
  let e : {i : Fin 9 // i ∉ F} ≃ Fin (9 - F.card) :=
    (Fintype.equivFin _).trans (finCongr hcard)
  refine ⟨Coloring.mk (fun x => e ⟨c x.1, ?_⟩) ?_⟩
  · have hx := x.2
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Finset.coe_filter, Set.mem_ofPred_eq] at hx
    exact fun h => hx.2 ⟨Finset.mem_univ _, h⟩
  · intro x y hxy h
    have : (⟨c x.1, by
        have hx := x.2
        simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Finset.coe_filter, Set.mem_ofPred_eq] at hx; exact fun h => hx.2 ⟨Finset.mem_univ _, h⟩⟩ :
        {i : Fin 9 // i ∉ F}) =
        ⟨c y.1, by
        have hy := y.2
        simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Finset.coe_filter, Set.mem_ofPred_eq] at hy; exact fun h => hy.2 ⟨Finset.mem_univ _, h⟩⟩ :=
      e.injective h
    exact c.valid hxy (congrArg Subtype.val this)

/-- **Subfamily exactness.**  In a 9-colouring of a non-8-colourable graph,
the union of any nonempty family `F` of colour classes is not
`(|F|-1)`-colourable (so its chromatic number is exactly `|F|`). -/
theorem subfamily_not_colorable (hnot8 : ¬ Nonempty (G.Coloring (Fin 8)))
    (c : G.Coloring (Fin 9)) {F : Finset (Fin 9)} (hF : 1 ≤ F.card) :
    ¬ Nonempty ((G.induce ((Finset.univ.filter (fun v => c v ∈ F) : Finset V) :
      Set V)).Coloring (Fin (F.card - 1))) := by
  intro cA
  have hF9 : F.card ≤ 9 := by
    have := Finset.card_le_univ F; simpa using this
  have hsum := colorable_add_of_partition (A := Finset.univ.filter (fun v => c v ∈ F))
    cA (colorable_compl_classes c F)
  exact hnot8 (colorable_congr (by omega) hsum)

omit [DecidableEq V] in
/-- Colour classes have size at most `α` when `AlphaLe G α`. -/
theorem color_class_card_le {α : ℕ} (hα : AlphaLe G α) (c : G.Coloring (Fin 9))
    (j : Fin 9) : (Finset.univ.filter (fun v => c v = j)).card ≤ α := by
  apply hα
  intro x hx y hy hxy hadj
  simp only [Finset.coe_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hx hy
  exact c.valid hadj (hx.trans hy.symm)

/-- **Exchange obstruction, 4-side.**  If `G` is not (4,6)-splittable and
`A` is the union of 4 classes of a 9-colouring, then moving any `x ∈ A`
to the complementary side either drops `A \ {x}` to 3-colourable or keeps
the enlarged complement 5-colourable.  A residual counterexample must
satisfy this for every 4-subfamily and every `x`. -/
theorem exchange_obstruction_4_6 (hnotsplit : ¬ IsSplittable G 4 6)
    (c : G.Coloring (Fin 9)) {F : Finset (Fin 9)} (_hF : F.card = 4)
    {x : V} (hx : x ∈ Finset.univ.filter (fun v => c v ∈ F)) :
    Nonempty ((G.induce (((Finset.univ.filter (fun v => c v ∈ F)).erase x :
        Finset V) : Set V)).Coloring (Fin 3)) ∨
    Nonempty ((G.induce ((insert x (Finset.univ \
        Finset.univ.filter (fun v => c v ∈ F)) : Finset V) : Set V)).Coloring (Fin 5)) := by
  by_cases h1 : Nonempty ((G.induce (((Finset.univ.filter (fun v => c v ∈ F)).erase x :
        Finset V) : Set V)).Coloring (Fin 3))
  · exact Or.inl h1
  by_cases h2 : Nonempty ((G.induce ((insert x (Finset.univ \
        Finset.univ.filter (fun v => c v ∈ F)) : Finset V) : Set V)).Coloring (Fin 5))
  · exact Or.inr h2
  exfalso; apply hnotsplit
  refine ⟨(Finset.univ.filter (fun v => c v ∈ F)).erase x,
    insert x (Finset.univ \ Finset.univ.filter (fun v => c v ∈ F)), ?_, h1, h2⟩
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  rw [Finset.mem_erase] at ha
  rw [Finset.mem_insert] at hb
  rcases hb with rfl | hb
  · exact ha.1 hab
  · rw [Finset.mem_sdiff] at hb
    exact hb.2 (hab ▸ ha.2)

/-- **Exchange obstruction, 6-side.**  Symmetrically, for `A` the union of
6 classes and any `x ∈ A`: either the complement enlarged by `x` is
3-colourable, or `A \ {x}` drops to 5-colourable. -/
theorem exchange_obstruction_6_4 (hnotsplit : ¬ IsSplittable G 4 6)
    (c : G.Coloring (Fin 9)) {F : Finset (Fin 9)} (_hF : F.card = 6)
    {x : V} (hx : x ∈ Finset.univ.filter (fun v => c v ∈ F)) :
    Nonempty ((G.induce ((insert x (Finset.univ \
        Finset.univ.filter (fun v => c v ∈ F)) : Finset V) : Set V)).Coloring (Fin 3)) ∨
    Nonempty ((G.induce (((Finset.univ.filter (fun v => c v ∈ F)).erase x :
        Finset V) : Set V)).Coloring (Fin 5)) := by
  by_cases h1 : Nonempty ((G.induce ((insert x (Finset.univ \
        Finset.univ.filter (fun v => c v ∈ F)) : Finset V) : Set V)).Coloring (Fin 3))
  · exact Or.inl h1
  by_cases h2 : Nonempty ((G.induce (((Finset.univ.filter (fun v => c v ∈ F)).erase x :
        Finset V) : Set V)).Coloring (Fin 5))
  · exact Or.inr h2
  exfalso; apply hnotsplit
  refine ⟨insert x (Finset.univ \ Finset.univ.filter (fun v => c v ∈ F)),
    (Finset.univ.filter (fun v => c v ∈ F)).erase x, ?_, h1, h2⟩
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha
  rw [Finset.mem_erase] at hb
  rcases ha with rfl | ha
  · exact hb.1 hab.symm
  · rw [Finset.mem_sdiff] at ha
    exact ha.2 (hab ▸ hb.2)

/-- **Residual obstruction package (conditional).**  A residual graph that
is not (4,6)-splittable and admits a 9-colouring satisfies both exchange
obstructions for every 4- and 6-subfamily, every colour class has size
≤ 3, and every subfamily union is chromatically exact.  This is the exact
finite wall; it is not a proof that the wall is empty. -/
theorem residual_obstruction_package (hres : IsResidual G)
    (hnotsplit : ¬ IsSplittable G 4 6) (c : G.Coloring (Fin 9)) :
    (∀ F : Finset (Fin 9), 1 ≤ F.card →
      ¬ Nonempty ((G.induce ((Finset.univ.filter (fun v => c v ∈ F) : Finset V) :
        Set V)).Coloring (Fin (F.card - 1)))) ∧
    (∀ j : Fin 9, (Finset.univ.filter (fun v => c v = j)).card ≤ 3) ∧
    (∀ (F : Finset (Fin 9)), F.card = 4 → ∀ x ∈ Finset.univ.filter (fun v => c v ∈ F),
      Nonempty ((G.induce (((Finset.univ.filter (fun v => c v ∈ F)).erase x :
          Finset V) : Set V)).Coloring (Fin 3)) ∨
      Nonempty ((G.induce ((insert x (Finset.univ \
          Finset.univ.filter (fun v => c v ∈ F)) : Finset V) : Set V)).Coloring (Fin 5))) ∧
    (∀ (F : Finset (Fin 9)), F.card = 6 → ∀ x ∈ Finset.univ.filter (fun v => c v ∈ F),
      Nonempty ((G.induce ((insert x (Finset.univ \
          Finset.univ.filter (fun v => c v ∈ F)) : Finset V) : Set V)).Coloring (Fin 3)) ∨
      Nonempty ((G.induce (((Finset.univ.filter (fun v => c v ∈ F)).erase x :
          Finset V) : Set V)).Coloring (Fin 5))) := by
  refine ⟨fun F hF => subfamily_not_colorable hres.2.2.1 c hF,
    fun j => color_class_card_le hres.1 c j,
    fun F hF x hx => exchange_obstruction_4_6 hnotsplit c hF hx,
    fun F hF x hx => exchange_obstruction_6_4 hnotsplit c hF hx⟩

end Erdos628Residual

#print axioms Erdos628Residual.residual_obstruction_package
#print axioms Erdos628Residual.subfamily_not_colorable
#print axioms Erdos628Residual.exchange_obstruction_4_6
