import OMAStatements.S_mo_236613

-- Credit: @Oceanswave

/-!
# Depth-1 tree cover from vertex and edge lists and depth-0 characterization

We prove MathOverflow 236613 (`OMA.S_mo_236613.main`):
1. Every singleton subgraph is a tree of radius `0 ≤ h` and every single-edge subgraph
   `G.subgraphOfAdj h` is a tree of radius `1`, so `edgeCover G vs es` forms a depth-1 tree cover
   of length `vs.length + es.length`.
2. A depth-0 tree cover forces every vertex in each covering tree to coincide with its root, which
   rules out edges and implies `G = ⊥`; conversely, when `G = ⊥`, `vs.map G.singletonSubgraph` is
   a depth-0 tree cover.
-/

namespace OMA.P_mo_236613

open SimpleGraph OMA.S_mo_236613

lemma singleton_tree_edist {V : Type} (G : SimpleGraph V) (v : V) (h : ℕ) :
    (G.singletonSubgraph v).coe.IsTree ∧
      ∃ r : (G.singletonSubgraph v).verts,
        ∀ u : (G.singletonSubgraph v).verts, (G.singletonSubgraph v).coe.edist r u ≤ h := by
  refine ⟨IsTree.coe_singletonSubgraph G v, ⟨v, Set.mem_singleton v⟩, fun u => ?_⟩
  have hu : u = ⟨v, Set.mem_singleton v⟩ := Subtype.ext (Set.mem_singleton_iff.mp u.2)
  rw [hu, SimpleGraph.edist_self]
  exact bot_le

lemma subgraphOfAdj_tree_edist {V : Type} (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) :
    (G.subgraphOfAdj hadj).coe.IsTree ∧
      ∃ r : (G.subgraphOfAdj hadj).verts,
        ∀ x : (G.subgraphOfAdj hadj).verts, (G.subgraphOfAdj hadj).coe.edist r x ≤ (1 : ℕ) := by
  refine ⟨IsTree.coe_subgraphOfAdj hadj, ⟨u, Set.mem_insert u {w}⟩, fun x => ?_⟩
  rcases Set.mem_insert_iff.mp x.2 with hxu | hxw
  · have hx : x = ⟨u, Set.mem_insert u {w}⟩ := Subtype.ext hxu
    rw [hx, SimpleGraph.edist_self]
    exact bot_le
  · have hx : x = ⟨w, Set.mem_insert_of_mem u (Set.mem_singleton w)⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp hxw)
    rw [hx]
    have hcoe : (G.subgraphOfAdj hadj).coe.Adj
        ⟨u, Set.mem_insert u {w}⟩ ⟨w, Set.mem_insert_of_mem u (Set.mem_singleton w)⟩ := rfl
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hcoe, Nat.cast_one]

end OMA.P_mo_236613

open SimpleGraph OMA.S_mo_236613 OMA.P_mo_236613 in
theorem OMA.solution : type_of% @OMA.S_mo_236613.main := by
  intro V G vs es hvs hes
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Covers, edgeCover]
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨v, -, rfl⟩
        exact singleton_tree_edist G v 1
      · rcases List.mem_map.mp h2 with ⟨e, -, rfl⟩
        exact subgraphOfAdj_tree_edist G e.property
    · intro v
      exact ⟨G.singletonSubgraph v,
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, hvs v, rfl⟩)), Set.mem_singleton v⟩
    · intro v w hvw
      rcases hes v w hvw with h1 | h2
      · exact ⟨G.subgraphOfAdj hvw,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨(v, w), hvw⟩, h1, rfl⟩)), rfl⟩
      · exact ⟨G.subgraphOfAdj hvw.symm,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨(w, v), hvw.symm⟩, h2, rfl⟩)),
          Sym2.eq_swap⟩
  · simp only [edgeCover, List.length_append, List.length_map]
  · constructor
    · rintro ⟨L, htrees, -, hedges⟩
      ext v w
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hvw
      rcases hedges v w hvw with ⟨H, hHL, hHvw⟩
      rcases (htrees H hHL).2 with ⟨r, hr⟩
      have hv0 : H.coe.edist r ⟨v, hHvw.fst_mem⟩ = 0 :=
        le_antisymm (by simpa only [Nat.cast_zero] using hr ⟨v, hHvw.fst_mem⟩) bot_le
      have hw0 : H.coe.edist r ⟨w, hHvw.snd_mem⟩ = 0 :=
        le_antisymm (by simpa only [Nat.cast_zero] using hr ⟨w, hHvw.snd_mem⟩) bot_le
      have hrv : r = ⟨v, hHvw.fst_mem⟩ := SimpleGraph.edist_eq_zero_iff.mp hv0
      have hrw : r = ⟨w, hHvw.snd_mem⟩ := SimpleGraph.edist_eq_zero_iff.mp hw0
      exact hvw.ne (congrArg Subtype.val (hrv.symm.trans hrw))
    · intro hbot
      refine ⟨vs.map G.singletonSubgraph, ?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨v, -, rfl⟩
        exact singleton_tree_edist G v 0
      · intro v
        exact ⟨G.singletonSubgraph v, List.mem_map.mpr ⟨v, hvs v, rfl⟩, Set.mem_singleton v⟩
      · intro v w hvw
        subst hbot
        exact False.elim ((SimpleGraph.bot_adj v w).mp hvw)
