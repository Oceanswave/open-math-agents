import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
Proves `BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H1`: decomposes `G` into
connected components (each cubic and bridgeless), builds an explicit 6-perfect-matching double
cover on any Class 1 component from a 3-edge-colouring, rules out `≤ 4` vertices for snark
components using the Handshaking Lemma and an explicit 3-edge-colouring of every simple graph on
`Fin 4`, applies `H2` to connected snark components on `Fin (2 * m)` (`3 ≤ m`), and glues the
component covers into a global Fulkerson cover on `G`.
-/

open SimpleGraph BergeFulkersonConjecture

private def k4ColorFn (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private def k4Color : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨k4ColorFn, by decide⟩

private lemma k4ColorFn_valid :
    ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      (a = c ∨ a = d ∨ b = c ∨ b = d) →
      k4ColorFn a b ≠ k4ColorFn c d := by
  decide

private lemma fin4_lineGraph_colorable3 (G : SimpleGraph (Fin 4)) :
    G.lineGraph.Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk (fun e => k4Color e.1) fun {e₁ e₂} hadj => ?_⟩
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  rcases hadj with ⟨hne, v, hv₁, hv₂⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.ne_of_adj he₁
      have hcd : c ≠ d := G.ne_of_adj he₂
      have hne' : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := fun h =>
        hne (Subtype.ext (Sym2.eq_iff.mpr h))
      have hshare : a = c ∨ a = d ∨ b = c ∨ b = d := by
        rw [Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> simp [h]
      exact k4ColorFn_valid a b c d hab hcd hne' hshare

open scoped Classical

private lemma walk_support_in_comp {V : Type} {G : SimpleGraph V} {C : G.ConnectedComponent}
    {a b : V} (p : G.Walk a b) (ha : a ∈ C.supp) : ∀ x ∈ p.support, x ∈ C.supp := by
  induction p with
  | nil =>
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ ha
  | @cons u v w huv q ih =>
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih ((C.mem_supp_congr_adj huv).mp ha) x hx

private def liftWalk {V : Type} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s),
      (∀ x ∈ p.support, x ∈ s) → (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) huv q, ha, hb, hs =>
    have hc : c ∈ s := hs c (by simp)
    have hadj : (G.induce s).Adj ⟨_, ha⟩ ⟨c, hc⟩ := huv
    .cons hadj (liftWalk q hc hb fun x hx => hs x (by simp [hx]))

private lemma liftWalk_edges_map {V : Type} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s)
      (hs : ∀ x ∈ p.support, x ∈ s),
      (liftWalk p ha hb hs).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons (v := c) huv q, ha, hb, hs => by
    have ih := liftWalk_edges_map q (hs c (by simp)) hb (fun x hx => hs x (by simp [hx]))
    change Sym2.map Subtype.val s(⟨_, ha⟩, ⟨c, hs c (by simp)⟩) ::
      (liftWalk q (hs c (by simp)) hb (fun x hx => hs x (by simp [hx]))).edges.map (Sym2.map Subtype.val) =
      s(_, c) :: q.edges
    rw [Sym2.map_mk, ih]

private lemma cover_of_class1 {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hcub : IsCubic G)
    (hcol : G.lineGraph.Colorable 3) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  obtain ⟨c⟩ := hcol
  let N : Fin 3 → G.Subgraph := fun k =>
    { verts := Set.univ
      Adj := fun u v => ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = k
      adj_sub := fun ⟨h, _⟩ => h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by simpa [Sym2.eq_swap] using hc⟩⟩ }
  have hN_pm : ∀ k : Fin 3, (N k).IsPerfectMatching := by
    intro k
    refine ⟨fun v _ => ?_, fun _ => Set.mem_univ _⟩
    let colAt : G.neighborFinset v → Fin 3 := fun w =>
      c ⟨s(v, w.1), (SimpleGraph.mem_neighborFinset G v w.1).mp w.2⟩
    have hcolAt_inj : Function.Injective colAt := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      by_contra hne
      have hwne : w₁ ≠ w₂ := fun h => hne (Subtype.ext h)
      have ha₁ : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).mp hw₁
      have ha₂ : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).mp hw₂
      have hedge_ne : (⟨s(v, w₁), ha₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), ha₂⟩ := by
        intro h
        have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hs with ⟨_, hw⟩ | ⟨hvw, _⟩
        · exact hwne hw
        · exact ha₂.ne hvw
      have hadj_lg : G.lineGraph.Adj ⟨s(v, w₁), ha₁⟩ ⟨s(v, w₂), ha₂⟩ :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hedge_ne, v, by simp, by simp⟩
      exact c.valid hadj_lg heq
    have hcard_eq : Fintype.card (G.neighborFinset v) = Fintype.card (Fin 3) := by
      rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hcub v, Fintype.card_fin]
    have hcolAt_surj : Function.Surjective colAt :=
      (Fintype.bijective_iff_injective_and_card colAt).mpr ⟨hcolAt_inj, hcard_eq⟩ |>.2
    obtain ⟨⟨w, hw⟩, hwk⟩ := hcolAt_surj k
    have havw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    refine ⟨w, ⟨havw, hwk⟩, fun u ⟨havu, huk⟩ => ?_⟩
    have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr havu
    have heq : colAt ⟨u, hu_mem⟩ = colAt ⟨w, hw⟩ := huk.trans hwk.symm
    exact congrArg Subtype.val (hcolAt_inj heq)
  let M : Fin 6 → G.Subgraph := fun i => N ⟨i.1 % 3, Nat.mod_lt i.1 (by decide)⟩
  refine ⟨M, fun i => hN_pm _, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    set k : Fin 3 := c ⟨s(u, v), he⟩
    have hfilt :
        (Finset.univ.filter fun i : Fin 6 => s(u, v) ∈ (M i).edgeSet) =
          {⟨k.1, by omega⟩, ⟨k.1 + 3, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, M, N, SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · rintro ⟨_, hci⟩
        have hmod : i.1 % 3 = k.1 := (congrArg Fin.val hci).symm
        have hlt6 : i.1 < 6 := i.2
        have hlt3 : k.1 < 3 := k.2
        by_cases h3 : i.1 < 3
        · left; exact Fin.ext (by dsimp only; omega)
        · right; exact Fin.ext (by dsimp only; omega)
      · rintro (rfl | rfl)
        · refine ⟨he, Fin.ext ?_⟩
          have hlt3 : k.1 < 3 := k.2
          change k.1 = k.1 % 3
          omega
        · refine ⟨he, Fin.ext ?_⟩
          have hlt3 : k.1 < 3 := k.2
          change k.1 = (k.1 + 3) % 3
          omega
    rw [hfilt, Finset.card_pair]
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private lemma subgraph_adj_comp_congr {V : Type} {G : SimpleGraph V}
    (MC : ∀ C : G.ConnectedComponent, Fin 6 → (G.induce C.supp).Subgraph)
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) (i : Fin 6)
    {u v : V} (hu₁ : u ∈ C₁.supp) (hv₁ : v ∈ C₁.supp)
    (hu₂ : u ∈ C₂.supp) (hv₂ : v ∈ C₂.supp) :
    (MC C₁ i).Adj ⟨u, hu₁⟩ ⟨v, hv₁⟩ ↔ (MC C₂ i).Adj ⟨u, hu₂⟩ ⟨v, hv₂⟩ := by
  subst hC
  rfl

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H1 := by
  intro h2 V _ _ G _ hcub hbr _
  have hcomp_cover : ∀ C : G.ConnectedComponent,
      ∃ MC : Fin 6 → (G.induce C.supp).Subgraph, IsPerfectMatchingCover (G.induce C.supp) 6 2 MC := by
    intro C
    let GC : SimpleGraph C.supp := G.induce C.supp
    have : Nonempty C.supp := C.nonempty_supp.to_subtype
    have hGC_conn : GC.Connected := ⟨fun u v => by
      have hreach : G.Reachable u.1 v.1 :=
        SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
      obtain ⟨p⟩ := hreach
      exact ⟨liftWalk p u.2 v.2 (walk_support_in_comp p u.2)⟩⟩
    have hGC_cub : IsCubic GC := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : (GC.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
          G.neighborFinset u.1 := by
        ext v
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
          Subtype.exists, GC, SimpleGraph.induce_adj]
        constructor
        · rintro ⟨w, _, huw, rfl⟩; exact huw
        · intro huv
          exact ⟨v, (C.mem_supp_congr_adj huv).mp u.2, huv, rfl⟩
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hcub u.1
    have hGC_br : GC.IsBridgeless := by
      intro e he hbridge
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u.1 v.1 := he
        have hnotbr : ¬ G.IsBridge s(u.1, v.1) := hbr s(u.1, v.1) hadj
        rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges] at hnotbr hbridge
        push Not at hnotbr
        obtain ⟨p, hp⟩ := hnotbr
        let p' := liftWalk p u.2 v.2 (walk_support_in_comp p u.2)
        have hmem : s(u, v) ∈ p'.edges := hbridge p'
        have hmap : Sym2.map Subtype.val s(u, v) ∈ p'.edges.map (Sym2.map Subtype.val) :=
          List.mem_map_of_mem hmem
        rw [liftWalk_edges_map] at hmap
        exact hp hmap
    by_cases hcol : GC.lineGraph.Colorable 3
    · exact cover_of_class1 GC hGC_cub hcol
    · have hhand : ∑ v : C.supp, GC.degree v = 2 * GC.edgeFinset.card :=
        GC.sum_degrees_eq_twice_card_edges
      have hsum3 : ∑ v : C.supp, GC.degree v = 3 * Fintype.card C.supp := by
        rw [Finset.sum_congr rfl (fun v _ => hGC_cub v), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_comm]
      have heven : 2 ∣ Fintype.card C.supp := by
        have : 3 * Fintype.card C.supp = 2 * GC.edgeFinset.card := hsum3.symm.trans hhand
        omega
      obtain ⟨m, hm⟩ := heven
      obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
      have hdeg_lt : 3 < Fintype.card C.supp := by
        have hlt := GC.degree_lt_card_verts ⟨v₀, hv₀⟩
        rwa [hGC_cub ⟨v₀, hv₀⟩] at hlt
      let e : C.supp ≃ Fin (2 * m) := (Fintype.equivFin C.supp).trans (finCongr hm)
      let G' : SimpleGraph (Fin (2 * m)) := GC.comap e.symm.toEmbedding
      have hG'_col : ¬ G'.lineGraph.Colorable 3 := by
        rintro ⟨c'⟩
        apply hcol
        have hedg : ∀ ed : GC.edgeSet, Sym2.map e ed.1 ∈ G'.edgeSet := by
          rintro ⟨ed, hed⟩
          induction ed using Sym2.ind with
          | _ a b => simpa [G'] using hed
        refine ⟨SimpleGraph.Coloring.mk (fun ed => c' ⟨Sym2.map e ed.1, hedg ed⟩) fun {ed₁ ed₂} hadj => ?_⟩
        rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
        rcases hadj with ⟨hne, v, hv₁, hv₂⟩
        apply c'.valid
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨fun h => hne (Subtype.ext (Sym2.map.injective e.injective (congrArg Subtype.val h))),
          e v, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
      have hm3 : 3 ≤ m := by
        by_contra hlt
        have hm2 : m = 2 := by omega
        subst hm2
        exact hG'_col (fin4_lineGraph_colorable3 G')
      let iso : GC ≃g G' :=
        { toEquiv := e
          map_rel_iff' := fun {a b} => by simp [G'] }
      have : Nonempty (Fin (2 * m)) := ⟨e ⟨v₀, hv₀⟩⟩
      have hG'_conn : G'.Connected := ⟨fun i j => by
        obtain ⟨p⟩ := hGC_conn (e.symm i) (e.symm j)
        exact ⟨(p.map iso.toHom).copy (e.apply_symm_apply i) (e.apply_symm_apply j)⟩⟩
      have hG'_cub : IsCubic G' := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : G'.neighborFinset i = (GC.neighborFinset (e.symm i)).map e.toEmbedding := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
            G', SimpleGraph.comap_adj]
          exact ⟨fun h => ⟨e.symm j, h, e.apply_symm_apply j⟩, fun ⟨w, hw, h⟩ => by subst h; simpa using hw⟩
        rw [hnb, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
        exact hGC_cub (e.symm i)
      have hG'_br : G'.IsBridgeless := by
        intro ed hed hbridge
        induction ed using Sym2.ind with
        | _ i j =>
          have hadj : GC.Adj (e.symm i) (e.symm j) := hed
          have hnotbr : ¬ GC.IsBridge s(e.symm i, e.symm j) := hGC_br _ hadj
          rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges] at hnotbr hbridge
          push Not at hnotbr
          obtain ⟨p, hp⟩ := hnotbr
          let hp' : G'.Walk i j := (p.map iso.toHom).copy (e.apply_symm_apply i) (e.apply_symm_apply j)
          have hmem : s(i, j) ∈ hp'.edges := hbridge hp'
          dsimp only [hp'] at hmem
          rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map, List.mem_map] at hmem
          obtain ⟨ed', hed', heq⟩ := hmem
          have hsym : ed' = s(e.symm i, e.symm j) :=
            Sym2.map.injective e.injective (by simpa [iso] using heq)
          exact hp (hsym ▸ hed')
      obtain ⟨M', hpm', hcov'⟩ := h2 m G' hm3 hG'_conn hG'_cub hG'_br hG'_col
      let MC : Fin 6 → GC.Subgraph := fun k =>
        { verts := Set.univ
          Adj := fun a b => (M' k).Adj (e a) (e b)
          adj_sub := fun h => by simpa [G'] using (M' k).adj_sub h
          edge_vert := fun _ => Set.mem_univ _
          symm := ⟨fun _ _ h => (M' k).symm.symm _ _ h⟩ }
      refine ⟨MC, fun k => ⟨fun a _ => ?_, fun _ => Set.mem_univ _⟩, fun ed hed => ?_⟩
      · obtain ⟨j, hj, hj_uniq⟩ := (hpm' k).1 ((hpm' k).2 (e a))
        refine ⟨e.symm j, by simpa [MC] using hj, fun b hb => ?_⟩
        have := hj_uniq (e b) hb
        simpa using congrArg e.symm this
      · induction ed using Sym2.ind with
        | _ a b =>
          have hed' : s(e a, e b) ∈ G'.edgeSet := by
            show GC.Adj (e.symm (e a)) (e.symm (e b))
            rw [e.symm_apply_apply, e.symm_apply_apply]
            exact hed
          have hfilt :
              (Finset.univ.filter fun k : Fin 6 => s(a, b) ∈ (MC k).edgeSet) =
              (Finset.univ.filter fun k : Fin 6 => s(e a, e b) ∈ (M' k).edgeSet) := by
            ext k
            simp [MC, SimpleGraph.Subgraph.mem_edgeSet]
          rw [hfilt]
          exact hcov' s(e a, e b) hed'
  choose MC hMC_pm hMC_cov using hcomp_cover
  let M : Fin 6 → G.Subgraph := fun k =>
    { verts := Set.univ
      Adj := fun u v =>
        ∃ h : G.connectedComponentMk v = G.connectedComponentMk u,
          (MC (G.connectedComponentMk u) k).Adj ⟨u, rfl⟩ ⟨v, h⟩
      adj_sub := fun ⟨h, hadj⟩ => (MC (G.connectedComponentMk _) k).adj_sub hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨h, hadj⟩ =>
        ⟨h.symm, (subgraph_adj_comp_congr MC h k rfl h.symm h rfl).mpr
          ((MC (G.connectedComponentMk u) k).symm.symm _ _ hadj)⟩⟩ }
  refine ⟨M, fun k => ⟨fun u _ => ?_, fun _ => Set.mem_univ _⟩, fun e he => ?_⟩
  · set C : G.ConnectedComponent := G.connectedComponentMk u
    obtain ⟨⟨w, hw⟩, hwu, hw_uniq⟩ := (hMC_pm C k).1 ((hMC_pm C k).2 ⟨u, rfl⟩)
    refine ⟨w, ⟨hw, hwu⟩, fun v ⟨hv, hvu⟩ => ?_⟩
    exact congrArg Subtype.val (hw_uniq ⟨v, hv⟩ hvu)
  · induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      set C : G.ConnectedComponent := G.connectedComponentMk u
      have hvC : G.connectedComponentMk v = C :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj.symm)
      have hedC : s(⟨u, rfl⟩, ⟨v, hvC⟩) ∈ (G.induce C.supp).edgeSet := hadj
      have hfilt :
          (Finset.univ.filter fun k : Fin 6 => s(u, v) ∈ (M k).edgeSet) =
          (Finset.univ.filter fun k : Fin 6 => s(⟨u, rfl⟩, ⟨v, hvC⟩) ∈ (MC C k).edgeSet) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M,
          SimpleGraph.Subgraph.mem_edgeSet]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hvC, h⟩⟩
      rw [hfilt]
      exact hMC_cov C s(⟨u, rfl⟩, ⟨v, hvC⟩) hedC
