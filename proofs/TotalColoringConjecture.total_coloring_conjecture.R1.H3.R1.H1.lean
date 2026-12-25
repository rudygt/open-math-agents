import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H1`

Reduces total colouring for arbitrary finite simple graphs of maximum degree `Δ ≥ 6` to
`Δ`-regular graphs on `Fin n`:
1. Pulls back any total colouring along an injective graph homomorphism `φ : G.Copy H`, showing
   `G.totalChromaticNumber ≤ H.totalChromaticNumber`.
2. Doubles `G` to `doubleGraph Δ G` on `V × Bool` by joining `(v, false)` to `(v, true)` whenever
   `G.degree v < Δ`, increasing every deficient degree by `1` while preserving maximum degree `≤ Δ`.
3. Iterates doubling `Δ` times to reach a `Δ`-regular supergraph, then transports it to
   `Fin (Fintype.card V)` via `Fintype.equivFin` and `SimpleGraph.Iso.comap`.
-/

open SimpleGraph

private lemma totalChromaticNumber_le_of_copy {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G.Copy H) : G.totalChromaticNumber ≤ H.totalChromaticNumber := by
  have hne : {n | H.TotalColorable n}.Nonempty :=
    ⟨Fintype.card W + Fintype.card H.edgeSet, H.totalColorable_card_add_card⟩
  have hcol : H.TotalColorable H.totalChromaticNumber := csInf_mem hne
  obtain ⟨c, hvv, hee, hve⟩ := hcol
  refine Nat.sInf_le ⟨Sum.elim (fun v => c (Sum.inl (φ v))) (fun e => c (Sum.inr (φ.mapEdgeSet e))),
    ?_, ?_, ?_⟩
  · exact fun u v huv => hvv _ _ (φ.toHom.map_rel huv)
  · exact fun e₁ e₂ hne' ⟨v, hv₁, hv₂⟩ => hee _ _ (fun h => hne' (φ.mapEdgeSet.injective h))
      ⟨φ v, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
  · exact fun v e hv => hve _ _ (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)

private def doubleGraph {V : Type} [Fintype V] (Δ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V × Bool) where
  Adj p q := (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ G.degree p.1 < Δ)
  symm := ⟨fun p q h => by
    rcases h with h | ⟨hv, h⟩ <;> [exact .inl ⟨h.1.symm, h.2.symm⟩; exact .inr ⟨hv.symm, Ne.symm h.1, hv ▸ h.2⟩]⟩
  loopless := ⟨fun p h => by rcases h with ⟨_, h⟩ | ⟨_, h, _⟩ <;> [exact G.irrefl h; exact h rfl]⟩

private instance doubleGraphDecidable {V : Type} [Fintype V] [DecidableEq V] (Δ : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (doubleGraph Δ G).Adj :=
  fun p q => inferInstanceAs
    (Decidable ((p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ G.degree p.1 < Δ)))

private def doubleGraph_copy {V : Type} [Fintype V] (Δ : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.Copy (doubleGraph Δ G) :=
  ⟨⟨fun v => (v, false), by intro u v huv; exact Or.inl ⟨rfl, huv⟩⟩,
    by intro u v h; exact congrArg Prod.fst h⟩

private lemma doubleGraph_degree_lt {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {b : Bool} (hlt : G.degree v < Δ) :
    (doubleGraph Δ G).degree (v, b) = G.degree v + 1 := by
  let emb : V ↪ V × Bool := ⟨fun w => (w, b), by intro x y h; exact congrArg Prod.fst h⟩
  let S : Finset (V × Bool) := (G.neighborFinset v).map emb
  have hnf : (doubleGraph Δ G).neighborFinset (v, b) = insert (v, !b) S := by
    ext ⟨w, c⟩
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
    change ((b = c ∧ G.Adj v w) ∨ (v = w ∧ b ≠ c ∧ G.degree v < Δ)) ↔
      ((w, c) = (v, !b) ∨ ∃ a ∈ G.neighborFinset v, (a, b) = (w, c))
    cases b <;> cases c <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, Prod.mk.injEq, and_false, and_self, and_true, eq_comm, exists_eq_right', exists_false, false_and, false_or, hlt, mem_neighborFinset, ne_eq, not_false_eq_true, not_true_eq_false, or_false, true_and]
  have hnotmem : (v, !b) ∉ S := by
    rw [Finset.mem_map]
    rintro ⟨a, -, heq⟩
    have hb : b = !b := congrArg Prod.snd heq
    cases b <;> simp at hb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnotmem,
    Finset.card_map, G.card_neighborFinset_eq_degree]

private lemma doubleGraph_degree_ge {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {b : Bool} (hge : ¬ G.degree v < Δ) :
    (doubleGraph Δ G).degree (v, b) = G.degree v := by
  let emb : V ↪ V × Bool := ⟨fun w => (w, b), by intro x y h; exact congrArg Prod.fst h⟩
  let S : Finset (V × Bool) := (G.neighborFinset v).map emb
  have hnf : (doubleGraph Δ G).neighborFinset (v, b) = S := by
    ext ⟨w, c⟩
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
    change ((b = c ∧ G.Adj v w) ∨ (v = w ∧ b ≠ c ∧ G.degree v < Δ)) ↔
      ∃ a ∈ G.neighborFinset v, (a, b) = (w, c)
    simp only [ne_eq, hge, and_comm, false_and, or_false, mem_neighborFinset, eq_comm, Prod.mk.injEq, ↓existsAndEq, true_and]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_map,
    G.card_neighborFinset_eq_degree]

private lemma fin_transport {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v = Δ)
    (hreg : ∀ (n Δ : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
      6 ≤ Δ → (∀ v : Fin n, K.degree v = Δ) → K.totalChromaticNumber ≤ Δ + 2)
    (hΔ : 6 ≤ Δ) :
    G.totalChromaticNumber ≤ Δ + 2 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hiso : (G.comap e.symm) ≃g G := SimpleGraph.Iso.comap e.symm G
  have hdeg' : ∀ i : Fin (Fintype.card V), (G.comap e.symm).degree i = Δ := by
    intro i
    rw [← hiso.degree_eq i]
    exact hdeg (hiso i)
  have hbound : (G.comap e.symm).totalChromaticNumber ≤ Δ + 2 :=
    hreg (Fintype.card V) Δ (G.comap e.symm) hΔ hdeg'
  exact (totalChromaticNumber_le_of_copy hiso.symm.toCopy).trans hbound

private lemma bound_of_regular_step (Δ : ℕ)
    (hreg : ∀ (n Δ : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
      6 ≤ Δ → (∀ v : Fin n, K.degree v = Δ) → K.totalChromaticNumber ≤ Δ + 2)
    (hΔ : 6 ≤ Δ) :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) → (∀ v, Δ - k ≤ G.degree v) →
      G.totalChromaticNumber ≤ Δ + 2 := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G _ hle hge
    exact fin_transport G (fun v => by have := hle v; have := hge v; omega) hreg hΔ
  | succ k ih =>
    intro V _ _ G _ hle hge
    have hle' : ∀ p : V × Bool, (doubleGraph Δ G).degree p ≤ Δ := by
      rintro ⟨v, b⟩
      by_cases hlt : G.degree v < Δ
      · rw [doubleGraph_degree_lt hlt]; omega
      · rw [doubleGraph_degree_ge hlt]; exact hle v
    have hge' : ∀ p : V × Bool, Δ - k ≤ (doubleGraph Δ G).degree p := by
      rintro ⟨v, b⟩
      have hv := hge v
      by_cases hlt : G.degree v < Δ
      · rw [doubleGraph_degree_lt hlt]; omega
      · rw [doubleGraph_degree_ge hlt]; omega
    exact (totalChromaticNumber_le_of_copy (doubleGraph_copy Δ G)).trans
      (ih (doubleGraph Δ G) hle' hge')

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H1 := by
  intro hreg V _ _ G _ hΔ
  exact bound_of_regular_step G.maxDegree hreg hΔ G.maxDegree G
    (fun v => G.degree_le_maxDegree v) (fun _ => by omega)
