import FormalConjectures.ErdosProblems.«597»

/-!
# Normal forms for the two obstructions in Baumgartner's partition relation
Credit: @Oceanswave
-/

namespace BaumgartnerRows
open Set Cardinal Ordinal
open scoped Cardinal Ordinal

abbrev W := (ω_ 1 : Ordinal.{0}).ToType

lemma small_initial (x : W) : (Iic x).Countable := by
  rw [← Iio_insert]
  apply Countable.insert
  apply le_aleph0_iff_set_countable.mp
  apply lt_aleph_one_iff.mp
  have h := lt_omega_iff_card_lt.mp (typein_lt_self x)
  rwa [← type_Iio_lt,card_type] at h

lemma large : ¬(univ : Set W).Countable := by
  rw [← le_aleph0_iff_set_countable,Cardinal.mk_univ]
  simp [W]

lemma thick_fiber (f : W → W) (b : W) (hb : ∀ x, f x ≤ b) :
    ∃ r : W, ¬ (f ⁻¹' {r}).Countable := by
  by_contra! h
  apply large
  apply ((small_initial b).biUnion (fun r _ => h r)).mono
  intro x _
  exact mem_iUnion₂.mpr ⟨f x,hb x,rfl⟩

lemma cofinal {s : Set W} (h : ¬s.Countable) (x : W) : ∃ y ∈ s, x < y := by
  by_contra! bad
  exact h ((small_initial x).mono bad)

lemma stabilizes (f : W → W) (hf : Monotone f) (b : W) (hb : ∀ x, f x ≤ b) :
    ∃ r : W, ¬ (f ⁻¹' {r}).Countable ∧ ∃ a, ∀ x ≥ a, f x = r := by
  obtain ⟨r,hr⟩ := thick_fiber f b hb
  obtain ⟨a,(ha : f a = r)⟩ := Set.nonempty_iff_ne_empty.mpr
    (show f ⁻¹' {r} ≠ ∅ from fun eq => hr (eq ▸ countable_empty))
  refine ⟨r,hr,a,fun x hx => ?_⟩
  obtain ⟨y,(hy : f y = r),hxy⟩ := cofinal hr x
  exact le_antisymm (hy ▸ hf hxy.le) (ha ▸ hf hx)

/-- Every embedded source block eventually lies in one target block, and
distinct source blocks have strictly increasing terminal rows. -/
theorem row_normal_form (e : (ℕ ×ₗ W) ↪o (W ×ₗ W)) :
    ∃ r : ℕ → W, StrictMono r ∧ ∀ n, ∃ a : W, ∀ x ≥ a, (ofLex (e (toLex (n,x)))).1 = r n := by
  let row (n : ℕ) (x : W) := (ofLex (e (toLex (n,x)))).1
  let col (n : ℕ) (x : W) := (ofLex (e (toLex (n,x)))).2
  have row_mono (n) : Monotone (row n) := by
    intro x y h
    have l := Prod.Lex.le_iff.mp (e.monotone (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,h⟩)
      : toLex (n,x) ≤ toLex (n,y)))
    exact l.elim le_of_lt (fun t => t.1.le)
  have cross (n m : ℕ) (hnm : n < m) (x y : W) :
      row n x < row m y ∨ row n x = row m y ∧ col n x < col m y :=
    Prod.Lex.lt_iff.mp (e.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hnm)))
  have nd : Nonempty W := by
    by_contra! bad
    exact large (Set.to_countable _)
  let z : W := Classical.choice nd
  have bounded (n : ℕ) (x : W) : row n x ≤ row (n+1) z :=
    (cross _ _ (Nat.lt_succ_self n) x z).elim le_of_lt (fun t => t.1.le)
  choose r hr a ha using fun n => stabilizes (row n) (row_mono n) _ (bounded n)
  refine ⟨r,?_,fun n => ⟨a n,ha n⟩⟩
  intro n m hnm
  have ne : r n ≠ r m := by
    intro eq
    let F := (row n) ⁻¹' {r n}
    have hsmall (x : F) : col n x < col m (a m) := by
      have hx : row n x = r n := x.2
      rcases cross n m hnm x (a m) with h|h
      · rw [hx,ha m _ le_rfl,eq] at h
        exact (lt_irrefl _ h).elim
      · exact h.2
    let map (x : F) : Iic (col m (a m)) := ⟨col n x,(hsmall x).le⟩
    have inj : Function.Injective map := by
      intro x y he
      have hv : col n x = col n y := congrArg Subtype.val he
      have hx : row n x = r n := x.2
      have hy : row n y = r n := y.2
      have same : e (toLex (n,x.val)) = e (toLex (n,y.val)) :=
        ofLex.injective (Prod.ext (hx.trans hy.symm) hv)
      exact Subtype.ext (congrArg (fun p : ℕ ×ₗ W => (ofLex p).2) (e.injective same))
    have : Countable (Iic (col m (a m))) := (small_initial _).to_subtype
    exact hr n ((countable_coe_iff.mp (inj.countable)) : F.Countable)
  exact lt_of_le_of_ne (by
    rcases cross n m hnm (a n) (a m) with h|h
    · simpa only [ha n _ le_rfl,ha m _ le_rfl] using h.le
    · simpa only [ha n _ le_rfl,ha m _ le_rfl] using h.1.le) ne

end BaumgartnerRows

namespace BaumgartnerRows
open Set Cardinal Ordinal
open scoped Cardinal Ordinal

lemma embed_uncountable {s : Set W} (hs : ¬s.Countable) : Nonempty (W ↪o s) := by
  have bound : typeLT W ≤ typeLT s := by
    rw [show typeLT W = ω_ 1 from type_toType _]
    by_contra! smaller
    apply hs
    apply le_aleph0_iff_set_countable.mp
    simpa only [card_type] using lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp smaller)
  obtain ⟨e⟩ := type_le_iff'.mp bound
  exact ⟨OrderEmbedding.ofStrictMono e (fun _ _ h => e.map_rel_iff.mpr h)⟩

lemma uncountable_tail (a : W) : ¬(Ici a).Countable := by
  intro hc
  exact large (((small_initial a).union hc).mono (fun x _ => le_total x a))

/-- A subset of the ordinal square contains a copy of ω₁·ω precisely
when a strictly increasing sequence of its rows has uncountable sections. -/
theorem red_rows_iff (s : Set (W ×ₗ W)) :
    (∃ e : (ℕ ×ₗ W) ↪o (W ×ₗ W), range e ⊆ s) ↔
      ∃ r : ℕ → W, StrictMono r ∧ ∀ n, ¬ {x : W | toLex (r n,x) ∈ s}.Countable := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨r,hr,hrows⟩ := row_normal_form e
    refine ⟨r,hr,fun n small => ?_⟩
    obtain ⟨a,ha⟩ := hrows n
    let F := {x : W | toLex (r n,x) ∈ s}
    have point (x : Ici a) : toLex (r n,(ofLex (e (toLex (n,x.val)))).2) = e (toLex (n,x.val)) :=
      ofLex.injective (Prod.ext (ha x x.2).symm rfl)
    let g (x : Ici a) : F := ⟨(ofLex (e (toLex (n,x.val)))).2,by change toLex (r n,_) ∈ s; rw [point x]; exact he (mem_range_self _)⟩
    have inj : Function.Injective g := by
      intro x y h
      have hc := congrArg Subtype.val h
      have eq : e (toLex (n,x.val)) = e (toLex (n,y.val)) :=
        ofLex.injective (Prod.ext ((ha x x.2).trans (ha y y.2).symm) hc)
      exact Subtype.ext (congrArg (fun p : ℕ ×ₗ W => (ofLex p).2) (e.injective eq))
    have : Countable F := small.to_subtype
    exact uncountable_tail a (countable_coe_iff.mp inj.countable)
  · rintro ⟨r,hr,h⟩
    let g (n : ℕ) := Classical.choice (embed_uncountable (h n))
    let f (p : ℕ ×ₗ W) := toLex (r (ofLex p).1, ((g (ofLex p).1 (ofLex p).2).val))
    have hf : StrictMono f := by
      rintro ⟨i,x⟩ ⟨j,y⟩ hij
      rcases Prod.Lex.lt_iff.mp hij with h|⟨h,hxy⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl (hr h))
      · change i = j at h
        subst j
        exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,(g i).strictMono hxy⟩)
    exact ⟨OrderEmbedding.ofStrictMono f hf,fun _ ⟨p,e⟩ => e ▸ (g (ofLex p).1 (ofLex p).2).property⟩

/-- Blue contains a weak copy of the countable complete bipartite graph
exactly when one infinite set has infinitely many common neighbors. -/
theorem biclique_iff {V : Type*} (B : SimpleGraph V) :
    (∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → B.Adj (f a) (f b)) ↔
    ∃ A : Set V, A.Infinite ∧ {v | ∀ a ∈ A, B.Adj a v}.Infinite := by
  classical
  constructor
  · rintro ⟨f,hf,h⟩
    let l := fun n : ℕ => f (Sum.inl n)
    let r := fun n : ℕ => f (Sum.inr n)
    refine ⟨range l,infinite_range_of_injective (hf.comp Sum.inl_injective),?_⟩
    apply (infinite_range_of_injective (hf.comp Sum.inr_injective) : (range r).Infinite).mono
    rintro _ ⟨j,rfl⟩ _ ⟨i,rfl⟩
    exact h _ _ (by simp)
  · rintro ⟨A,ha,hC⟩
    let C := {v | ∀ a ∈ A, B.Adj a v}
    have : Infinite A := ha.to_subtype
    have : Infinite C := hC.to_subtype
    let l := Infinite.natEmbedding A
    let r := Infinite.natEmbedding C
    let f : ℕ ⊕ ℕ → V := Sum.elim (fun n => (l n).val) (fun n => (r n).val)
    have sep (i j) : (l i).val ≠ (r j).val := (B.ne_of_adj ((r j).property _ (l i).property))
    refine ⟨f,?_,?_⟩
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (l.injective (Subtype.ext h))
      · exact (sep i j h).elim
      · exact (sep j i h.symm).elim
      · exact congrArg Sum.inr (r.injective (Subtype.ext h))
    · rintro (i|i) (j|j) h <;> try simp at h
      · exact (r j).property _ (l i).property
      · exact ((r i).property _ (l j).property).symm

end BaumgartnerRows

namespace BaumgartnerRows
open Set Ordinal
open scoped Cardinal Ordinal

/-- A graph in row coordinates with these two section bounds gives an actual
counterexample to the ordinal partition statement in the problem library. -/
theorem constructs_counterexample (B : SimpleGraph (W ×ₗ W))
    (red : ∀ s : Set (W ×ₗ W), Bᶜ.IsClique s →
      ∀ r : ℕ → W, StrictMono r → ∃ n, {x : W | toLex (r n,x) ∈ s}.Countable)
    (blue : ∀ A : Set (W ×ₗ W), A.Infinite → {v | ∀ a ∈ A, B.Adj a v}.Finite) :
    ¬ Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω)
      (completeBipartiteGraph ℕ ℕ) := by
  classical
  have sq : typeLT (W ×ₗ W) = (ω_ 1) ^ (2 : ℕ) := by
    change (typeLT W) * (typeLT W) = _
    rw [type_toType,pow_two]
  have rect : typeLT (ℕ ×ₗ W) = (ω_ 1) * ω := by
    change (typeLT W) * (typeLT ℕ) = _
    rw [type_toType,type_nat_lt]
  let E := OrderIso.ofRelIsoLT (Classical.choice
    (type_eq.mp (sq.trans (type_toType _).symm)))
  let G := B.comap E.symm
  intro ramsey
  rcases ramsey Gᶜ G isCompl_compl.symm with ⟨s,hs,ht⟩ | ⟨f,hf,hadj⟩
  · let D := OrderIso.ofRelIsoLT (Classical.choice (type_eq.mp (rect.trans ht.symm)))
    let g (p : ℕ ×ₗ W) := E.symm (D p).val
    have mono : StrictMono g := fun _ _ h => E.symm.strictMono (D.strictMono h)
    let e := OrderEmbedding.ofStrictMono g mono
    have clique : Bᶜ.IsClique (range e) := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
      have diff : (D i).val ≠ (D j).val := fun h => hne (congrArg E.symm h)
      have edge := (SimpleGraph.compl_adj _ _ _).mp (hs (D i).property (D j).property diff)
      exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hne,edge.2⟩
    obtain ⟨r,hr,hrows⟩ := (red_rows_iff (range e)).mp ⟨e,Subset.rfl⟩
    obtain ⟨n,small⟩ := red _ clique r hr
    exact hrows n small
  · obtain ⟨A,hA,hN⟩ := (biclique_iff B).mp
      ⟨E.symm ∘ f,E.symm.injective.comp hf,hadj⟩
    exact hN (blue A hA)

end BaumgartnerRows

#print axioms BaumgartnerRows.row_normal_form
#print axioms BaumgartnerRows.red_rows_iff
#print axioms BaumgartnerRows.biclique_iff
#print axioms BaumgartnerRows.constructs_counterexample
