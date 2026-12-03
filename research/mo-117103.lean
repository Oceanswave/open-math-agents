import OMAStatements.S_mo_117103

/-!
# Countable unions of discrete subspaces and compact metric factors
Credit: @Oceanswave

The layers in a discrete subset of a product can be indexed by a countable
basis of its second factor. In the reverse direction, place a sequence of
discrete sets at distinct isolated heights. Compactness makes projection
commute with closure and lets us lift Lindelöfness through the projection.
-/

namespace OMA.R_mo_117103_R1
open OMA.S_mo_117103 Set Topology TopologicalSpace
universe u
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The projection of a discrete set onto the first coordinate is σ-discrete. -/
lemma project_layers [SecondCountableTopology Y] (D : Set (X × Y))
    (hd : DiscreteTopology D) :
    ∃ A : ℕ → Set X, (∀ n, IsDiscrete (A n)) ∧ ⋃ n, A n = Prod.fst '' D := by
  classical
  let layer (v : Set Y) : Set X := {x | ∃ y ∈ v, (x,y) ∈ D ∧
    ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ (u ×ˢ v) ∩ D ⊆ {(x,y)}}
  have disc (v : Set Y) : IsDiscrete (layer v) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro x ⟨y,hy,hxy,u,hu,hxu,honly⟩
    refine ⟨u,hu,eq_singleton_iff_unique_mem.mpr ⟨⟨hxu,y,hy,hxy,u,hu,hxu,honly⟩,?_⟩⟩
    rintro z ⟨hz,z',hz',hzz',_⟩
    have eq : (z,z') = (x,y) := honly ⟨⟨hz,hz'⟩,hzz'⟩
    exact congrArg Prod.fst eq
  let B := countableBasis Y
  let A (n : ℕ) := (Encodable.decode (α := ↥B) n).elim ∅ (fun b => layer b.1)
  have one (b : B) : A (Encodable.encode b) = layer b.1 := by simp [A]
  refine ⟨A, fun n => ?_, subset_antisymm ?_ ?_⟩
  · dsimp only [A]
    cases Encodable.decode (α := ↥B) n with
    | none => simpa using (Set.subsingleton_empty : (∅ : Set X).Subsingleton).isDiscrete
    | some b => simpa using disc b.1
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    dsimp only [A] at hn
    cases e : Encodable.decode (α := ↥B) n with
    | none => simp [e] at hn
    | some b =>
      simp only [e,Option.elim_some] at hn
      obtain ⟨y,_,hxy,_⟩ := hn
      exact ⟨(x,y),hxy,rfl⟩
  · rintro _ ⟨⟨x,y⟩,hxy,rfl⟩
    obtain ⟨w,hw,he⟩ := discreteTopology_subtype_iff'.mp hd (x,y) hxy
    have hwxy : (x,y) ∈ w := ((he ▸ mem_singleton (x,y)) : (x,y) ∈ w ∩ D).1
    obtain ⟨u,v,hu,hv,hxu,hyv,huv⟩ := isOpen_prod_iff.mp hw x y hwxy
    obtain ⟨b,hb,hyb,hbv⟩ := (isBasis_countableBasis Y).isOpen_iff.mp hv y hyv
    refine mem_iUnion.mpr ⟨Encodable.encode (⟨b,hb⟩ : B),?_⟩
    rw [one]
    exact ⟨y,hyb,hxy,u,hu,hxu,fun z hz => he ▸
      (show z ∈ w ∩ D from ⟨huv ⟨hz.1.1,hbv hz.1.2⟩,hz.2⟩)⟩

/-- Every sequence of discrete sets can be placed at discrete heights in Y. -/
lemma lift_layers [T2Space Y] [Infinite Y] (A : ℕ → Set X)
    (ha : ∀ n, IsDiscrete (A n)) :
    ∃ D : Set (X × Y), DiscreteTopology D ∧ Prod.fst '' D = ⋃ n, A n := by
  obtain ⟨t,ht⟩ := exists_topology_isEmbedding_nat Y
  let D : Set (X × Y) := {z | ∃ n, z.1 ∈ A n ∧ z.2 = t n}
  refine ⟨D,discreteTopology_subtype_iff'.mpr ?_,?_⟩
  · rintro ⟨x,y⟩ ⟨n,hxn,rfl⟩
    obtain ⟨u,hu,eu⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (ha n) x hxn
    obtain ⟨v,hv,ev⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      ht.isInducing.isDiscrete_range (t n) (mem_range_self n)
    refine ⟨u ×ˢ v,hu.prod hv,eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
    · exact ⟨⟨((eu ▸ mem_singleton x) : x ∈ u ∩ A n).1,
        ((ev ▸ mem_singleton (t n)) : t n ∈ v ∩ range t).1⟩,n,hxn,rfl⟩
    · rintro ⟨a,b⟩ ⟨⟨hau,hbv⟩,m,ham,hm⟩
      change b = t m at hm
      subst b
      have em : t m = t n := (eq_singleton_iff_unique_mem.mp ev).2 _ ⟨hbv,mem_range_self m⟩
      obtain rfl := ht.injective em
      have ea : a = x := (eq_singleton_iff_unique_mem.mp eu).2 _ ⟨hau,ham⟩
      subst a
      rfl
  · ext x
    constructor
    · rintro ⟨z,⟨n,hn,_⟩,rfl⟩
      exact mem_iUnion.mpr ⟨n,hn⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨(x,t n),⟨n,hn,rfl⟩,rfl⟩

/-- Compact fibers turn finite subcovers of each fiber into an open cover downstairs. -/
lemma lindelof_cylinder [CompactSpace Y] {s : Set X} (hs : IsLindelof s) :
    IsLindelof ((Prod.fst : X × Y → X) ⁻¹' s) := by
  classical
  apply isLindelof_of_countable_subcover
  intro ι U hU hcov
  let V (F : Finset ι) : Set (X × Y) := ⋃ i ∈ F, U i
  let W (F : Finset ι) : Set X := (Prod.fst '' (V F)ᶜ)ᶜ
  have hw (F) : IsOpen (W F) :=
    (isClosedMap_fst_of_compactSpace _ (isOpen_biUnion (fun i _ => hU i)).isClosed_compl).isOpen_compl
  have inside (x : X) (F) : x ∈ W F ↔ ∀ y : Y, (x,y) ∈ V F := by
    simp [W,Set.mem_image,Prod.exists]
  have cover : s ⊆ ⋃ F, W F := by
    intro x hx
    obtain ⟨F,hF⟩ := (isCompact_univ (X := Y)).elim_finite_subcover
      (fun i => (fun y => (x,y)) ⁻¹' U i)
      (fun i => (hU i).preimage (continuous_const.prodMk continuous_id))
      (fun y _ => by simpa using hcov (show (x,y) ∈ Prod.fst ⁻¹' s from hx))
    refine mem_iUnion.mpr ⟨F,(inside x F).mpr (fun y => ?_)⟩
    simpa [V] using hF (mem_univ y)
  obtain ⟨C,hC,hcover⟩ := hs.elim_countable_subcover W hw cover
  refine ⟨⋃ F ∈ C, (F : Set ι),hC.biUnion (fun F _ => F.countable_toSet),?_⟩
  rintro ⟨x,y⟩ hx
  obtain ⟨F,hFC,hxF⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp ((inside x F).mp hxF y)
  exact mem_iUnion₂.mpr ⟨i,mem_iUnion₂.mpr ⟨F,hFC,hi⟩,hz⟩

theorem product_iff [CompactSpace Y] [T2Space Y] [Infinite Y] [SecondCountableTopology Y] :
    DiscretelyLindelof (X × Y) ↔
      ∀ A : ℕ → Set X, (∀ n, IsDiscrete (A n)) → IsLindelof (closure (⋃ n, A n)) := by
  constructor
  · intro h A ha
    obtain ⟨D,hd,eq⟩ := lift_layers (Y := Y) A ha
    rw [← eq,isClosedMap_fst_of_compactSpace.closure_image_eq_of_continuous continuous_fst]
    exact (h D hd).image continuous_fst
  · intro h D hd
    obtain ⟨A,ha,eq⟩ := project_layers D hd
    have hl := h A ha
    rw [eq] at hl
    apply (lindelof_cylinder (Y := Y) hl).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun z hz => subset_closure (mem_image_of_mem _ hz))
      (isClosed_closure.preimage continuous_fst)

end OMA.R_mo_117103_R1

namespace OMA.R_mo_117103_R1
open OMA.S_mo_117103 Set Topology TopologicalSpace
universe v

/-- Adjoin a countable cofinite open subspace meeting every nonempty open set.
The old space is a closed subspace with its original topology. -/
lemma cofinite_extension {X : Type v} [TopologicalSpace X] (hx : DiscretelyLindelof X) :
    ∃ (Y : Type v) (_ : TopologicalSpace Y) (f : X → Y) (r : ℕ → Y),
      IsClosedEmbedding f ∧ DiscretelyLindelof Y ∧ Function.Injective r ∧ Dense (range r) ∧
      ∀ U : Set Y, IsOpen U → U.Nonempty → ((r ⁻¹' U)ᶜ : Set ℕ).Finite := by
  let left : X → X ⊕ ℕ := Sum.inl
  let right : ℕ → X ⊕ ℕ := Sum.inr
  let t : TopologicalSpace (X ⊕ ℕ) := {
    IsOpen s := IsOpen (left ⁻¹' s) ∧ (s.Nonempty → ((right ⁻¹' s)ᶜ : Set ℕ).Finite)
    isOpen_univ := ⟨by simp,by simp⟩
    isOpen_inter s t hs ht := by
      refine ⟨hs.1.inter ht.1,fun ⟨x,hxs,hxt⟩ => ?_⟩
      simpa only [preimage_inter,compl_inter] using (hs.2 ⟨x,hxs⟩).union (ht.2 ⟨x,hxt⟩)
    isOpen_sUnion S h := by
      refine ⟨?_,?_⟩
      · rw [preimage_sUnion]
        exact isOpen_biUnion fun s hs => (h s hs).1
      · rintro ⟨x,s,hs,hxs⟩
        exact ((h s hs).2 ⟨x,hxs⟩).subset (compl_subset_compl.mpr (preimage_mono (subset_sUnion_of_mem hs))) }
  have left_emb : IsClosedEmbedding (left : X → (X ⊕ ℕ)) := by
    apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    · exact ⟨fun _ h => h.1⟩
    · exact Sum.inl_injective
    · intro C hC
      apply isOpen_compl_iff.mp
      change IsOpen (left ⁻¹' (left '' C)ᶜ) ∧ _
      refine ⟨?_,?_⟩
      · rwa [show left ⁻¹' (left '' C)ᶜ = Cᶜ by ext x; change (¬ ∃ y ∈ C, Sum.inl y = (Sum.inl x : X ⊕ ℕ)) ↔ x ∉ C; simp, isOpen_compl_iff]
      · intro _
        rw [show ((right ⁻¹' (left '' C)ᶜ)ᶜ : Set ℕ) = ∅ by ext n; change (¬¬ ∃ x ∈ C, Sum.inl x = (Sum.inr n : X ⊕ ℕ)) ↔ False; simp]
        exact finite_empty

  have right_finite_closed {s : Set ℕ} (hs : s.Finite) :
      IsClosed ((right : ℕ → (X ⊕ ℕ)) '' s) := by
    apply isOpen_compl_iff.mp
    change IsOpen (left ⁻¹' (right '' s)ᶜ) ∧ _
    constructor
    · rw [show left ⁻¹' ((right : ℕ → (X ⊕ ℕ)) '' s)ᶜ = univ by ext x; change (¬ ∃ n ∈ s, Sum.inr n = (Sum.inl x : X ⊕ ℕ)) ↔ True; simp]
      exact isOpen_univ
    · intro _
      rwa [show ((right ⁻¹' ((right : ℕ → (X ⊕ ℕ)) '' s)ᶜ)ᶜ : Set ℕ) = s by ext n; change (¬¬ ∃ m ∈ s, Sum.inr m = (Sum.inr n : X ⊕ ℕ)) ↔ n ∈ s; simp]

  have right_dense : Dense (range (right : ℕ → (X ⊕ ℕ))) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    have hf : ((right ⁻¹' U)ᶜ : Set ℕ).Finite := hU.2 hne
    obtain ⟨n,hn⟩ := hf.exists_notMem
    exact ⟨right n,by simpa using hn,mem_range_self n⟩

  have extend_discrete : DiscretelyLindelof ((X ⊕ ℕ)) := by
    intro D hd
    let L : Set X := left ⁻¹' D
    let R : Set ℕ := right ⁻¹' D
    have hl : IsDiscrete L := (isDiscrete_iff_discreteTopology.mpr hd).preimage
      left_emb.continuous.continuousOn left_emb.injective
    have hr : R.Finite := by
      rcases R.eq_empty_or_nonempty with h|⟨n,hn⟩
      · rw [h]; exact finite_empty
      obtain ⟨U,hu,he⟩ := discreteTopology_subtype_iff'.mp hd (right n) hn
      have hnu := (eq_singleton_iff_unique_mem.mp he).1.1
      have hf : ((right ⁻¹' U)ᶜ : Set ℕ).Finite := hu.2 ⟨right n,hnu⟩
      apply (hf.insert n).subset
      intro m hm
      by_cases hmu : right m ∈ U
      · exact Or.inl (Sum.inr_injective (α := X) ((eq_singleton_iff_unique_mem.mp he).2 _ ⟨hmu,hm⟩))
      · exact Or.inr hmu
    have eq : D = left '' L ∪ right '' R := by
      apply Subset.antisymm
      · intro z hz
        cases z with
        | inl x => exact Or.inl ⟨x,hz,rfl⟩
        | inr n => exact Or.inr ⟨n,hz,rfl⟩
      · exact union_subset (image_preimage_subset _ _) (image_preimage_subset _ _)
    rw [eq,closure_union,left_emb.isClosedMap.closure_image_eq_of_continuous left_emb.continuous,
      (right_finite_closed hr).closure_eq]
    exact ((hx L (isDiscrete_iff_discreteTopology.mp hl)).image left_emb.continuous).union
      ((hr.image right).isCompact.isLindelof)
  exact ⟨X ⊕ ℕ,t,left,right,left_emb,extend_discrete,Sum.inr_injective,right_dense,
    fun _ hU hn => hU.2 hn⟩

/-- With no separation axiom, the universal interval-product assertion is
equivalent to Lindelöfness of all discretely Lindelöf spaces. -/
theorem universal_iff : (type_of% @OMA.S_mo_117103.main.{v}) ↔
    ∀ (X : Type v) [TopologicalSpace X], DiscretelyLindelof X → LindelofSpace X := by
  constructor
  · intro h X _ hx
    let : Infinite unitInterval := Set.Icc.infinite (show (0:ℝ)<1 by norm_num)
    obtain ⟨Y,t,f,r,emb,hy,_,dense,_⟩ := cofinite_extension hx
    let A (n : ℕ) : Set Y := {r n}
    have he := (product_iff (X := Y) (Y := unitInterval)).mp
      (h Y hy) A
      (fun n => Set.Subsingleton.isDiscrete (s := A n) (by intro a ha b hb; exact (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm))
    have eq : ⋃ n, A n = range r := by ext z; simp [A,eq_comm]
    rw [eq,dense.closure_eq] at he
    constructor
    simpa using emb.isLindelof_preimage he
  · intro h X _ hx D _
    have := h X hx
    exact (lindelof_cylinder (Y := unitInterval) (isLindelof_univ (X := X))).of_isClosed_subset
      isClosed_closure (fun _ _ => mem_univ _)

end OMA.R_mo_117103_R1

namespace OMA.R_mo_117103_R1
open OMA.S_mo_117103 Set Topology
universe w
variable {X : Type w} [TopologicalSpace X]

/-- A maximal family of points and isolating open refinements covers the space
together with the closure of its distinguished points (Šapirovskiĭ's lemma). -/
lemma isolate_cover {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ (D : Set X) (V : D → Set X), IsDiscrete D ∧
      (∀ p, IsOpen (V p) ∧ V p ∩ D = {p.1} ∧ ∃ i, V p ⊆ U i) ∧
      ∀ x, x ∈ closure D ∨ ∃ p, x ∈ V p := by
  classical
  let Good (P : Set (X × Set X)) := (∀ p ∈ P, IsOpen p.2 ∧ p.1 ∈ p.2 ∧ ∃ i, p.2 ⊆ U i) ∧
    ∀ p ∈ P, ∀ q ∈ P, q.1 ∈ p.2 → p = q
  obtain ⟨P,hP⟩ : ∃ P, Maximal Good P := by
    apply zorn_subset {P | Good P}
    intro C hC chain
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun _ => subset_sUnion_of_mem⟩
    · rintro p ⟨T,hTC,hp⟩
      exact (hC hTC).1 p hp
    · rintro p ⟨T,hT,hp⟩ q ⟨S,hS,hq⟩ hi
      rcases chain.total hT hS with h|h
      · exact (hC hS).2 _ (h hp) _ hq hi
      · exact (hC hT).2 _ hp _ (h hq) hi
  let D := Prod.fst '' P
  have ex (d : D) : ∃ v, (d.1,v) ∈ P := by
    obtain ⟨⟨x,v⟩,hv,he⟩ := d.2
    exact ⟨v,he ▸ hv⟩
  choose V hV using ex
  have hv (d : D) : IsOpen (V d) ∧ V d ∩ D = {d.1} ∧ ∃ i, V d ⊆ U i := by
    obtain ⟨o,mem,refineU⟩ := hP.1.1 _ (hV d)
    refine ⟨o,eq_singleton_iff_unique_mem.mpr ⟨⟨mem,d.2⟩,?_⟩,refineU⟩
    rintro x ⟨hx,q,hq,rfl⟩
    exact congrArg Prod.fst (hP.1.2 _ (hV d) q hq hx).symm
  refine ⟨D,V,isDiscrete_iff_forall_mem_exists_isOpen.mpr
    (fun x hx => ⟨_,(hv ⟨x,hx⟩).1,(hv ⟨x,hx⟩).2.1⟩),hv,?_⟩
  intro x
  by_contra! h
  obtain ⟨i,hi⟩ := hc x
  let v := U i ∩ (closure D)ᶜ
  have hnew : Good (insert (x,v) P) := by
    refine ⟨?_,?_⟩
    · rintro p (rfl|hp)
      · exact ⟨(ho i).inter isClosed_closure.isOpen_compl,⟨hi,h.1⟩,i,inter_subset_left⟩
      · exact hP.1.1 _ hp
    · rintro p (rfl|hp) q (rfl|hq) hmem
      · rfl
      · exact (hmem.2 (subset_closure (mem_image_of_mem _ hq))).elim
      · let d : D := ⟨p.1,mem_image_of_mem _ hp⟩
        have eq := hP.1.2 p hp _ (hV d) (hP.1.1 p hp).2.1
        have eu : p.2 = V d := congrArg Prod.snd eq
        exact (h.2 d (eu ▸ hmem)).elim
      · exact hP.1.2 p hp q hq hmem
  have mem : (x,v) ∈ P := hP.2 hnew (subset_insert _ _) (mem_insert _ _)
  exact h.1 (subset_closure (mem_image_of_mem _ mem))

/-- A discretely Lindelöf space of countable spread is Lindelöf. -/
lemma of_countable_spread (hx : DiscretelyLindelof X)
    (h : ∀ D : Set X, IsDiscrete D → D.Countable) : LindelofSpace X := by
  constructor
  apply isLindelof_of_countable_subcover
  intro ι U ho hc
  obtain ⟨D,V,hd,hv,cover⟩ := isolate_cover U ho fun x => mem_iUnion.mp (hc (mem_univ x))
  obtain ⟨C,hC,sub⟩ := (hx D (isDiscrete_iff_discreteTopology.mp hd)).elim_countable_subcover U ho
    (fun x _ => hc (mem_univ x))
  choose i hi using fun d => (hv d).2.2
  have : Countable D := (h D hd).to_subtype
  refine ⟨C ∪ range i,hC.union (countable_range i),?_⟩
  intro x _
  rcases cover x with hx|⟨d,hm⟩
  · obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion₂.mpr ⟨k,Or.inl hk,hxk⟩
  · exact mem_iUnion₂.mpr ⟨i d,Or.inr (mem_range_self d),hi d hm⟩

end OMA.R_mo_117103_R1

namespace OMA.R_mo_117103_R1
open OMA.S_mo_117103 Set Topology
universe z

/-- The chain-cover case, restricted to separable spaces of uncountable spread
with a fixed cofinite sequence. -/
def H1 : Prop := ∀ (X : Type z) [TopologicalSpace X], (∃ e : ℕ → X, Function.Injective e ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ((e ⁻¹' U)ᶜ : Set ℕ).Finite) →
  DiscretelyLindelof X → (∃ E : Set X, IsDiscrete E ∧ ¬ E.Countable) → (∀ C : Set (Set X), IsChain (· ⊆ ·) C → (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
    ∃ B ⊆ C, B.Countable ∧ ⋃₀ B = univ)

/-- In the linearly Lindelöf case only a residual part of the cover remains.
The neighborhoods each isolate a different point of an uncountable discrete set.
A single open set already covers its entire closure. -/
def H2 : Prop := ∀ (X : Type z) [TopologicalSpace X], (∃ e : ℕ → X, Function.Injective e ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ((e ⁻¹' U)ᶜ : Set ℕ).Finite) →
  DiscretelyLindelof X → (∀ C : Set (Set X), IsChain (· ⊆ ·) C → (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
    ∃ B ⊆ C, B.Countable ∧ ⋃₀ B = univ) → ∀ (D : Set X), IsDiscrete D → ¬ D.Countable →
    ∀ (V : D → Set X) (G : Set X), IsOpen G → closure D ⊆ G →
    (∀ d, IsOpen (V d) ∧ V d ∩ D = {d.1}) →
    (∀ x, x ∈ G ∨ ∃ d, x ∈ V d) →
    ∃ C : Set D, C.Countable ∧ ∀ x, x ∈ G ∨ ∃ d ∈ C, x ∈ V d

lemma normalized_lindelof (h₁ : H1.{z}) (h₂ : H2.{z}) {X : Type z} [TopologicalSpace X]
    (he : (∃ e : ℕ → X, Function.Injective e ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ((e ⁻¹' U)ᶜ : Set ℕ).Finite)) (hx : DiscretelyLindelof X) : LindelofSpace X := by
  classical
  by_cases spread : ∀ D : Set X, IsDiscrete D → D.Countable
  · exact of_countable_spread hx spread
  push Not at spread
  have chains := h₁ X he hx spread
  constructor
  apply isLindelof_of_countable_subcover
  intro ι U ho hc
  obtain ⟨D,V,hd,hv,cover⟩ := isolate_cover U ho fun x => mem_iUnion.mp (hc (mem_univ x))
  choose i hi using fun d => (hv d).2.2
  obtain ⟨C,hC,sub⟩ := (hx D (isDiscrete_iff_discreteTopology.mp hd)).elim_countable_subcover U ho
    (fun x _ => hc (mem_univ x))
  let G := ⋃ i ∈ C, U i
  have hcover : ∀ x, x ∈ G ∨ ∃ p, x ∈ V p :=
    fun x => (cover x).imp (fun h => sub h) id
  have cap : ∃ T : Set D, T.Countable ∧ ∀ x, x ∈ G ∨ ∃ p ∈ T, x ∈ V p := by
    by_cases hcD : D.Countable
    · have : Countable D := hcD.to_subtype
      exact ⟨univ,countable_univ,fun x => (hcover x).imp_right (fun ⟨d,hm⟩ => ⟨d,mem_univ _,hm⟩)⟩
    · exact h₂ X he hx chains D hd hcD V G (isOpen_biUnion (fun i _ => ho i)) sub
        (fun d => ⟨(hv d).1,(hv d).2.1⟩) hcover
  obtain ⟨T,hT,captures⟩ := cap
  refine ⟨C ∪ i '' T,hC.union (hT.image _),?_⟩
  intro x _
  rcases captures x with hm|⟨d,hdt,hxv⟩
  · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨j,Or.inl hj,hxj⟩
  · exact mem_iUnion₂.mpr ⟨i d,Or.inr (mem_image_of_mem _ hdt),hi d hxv⟩

lemma combine : H1.{z} → H2.{z} → type_of% @OMA.S_mo_117103.main.{z} := by
  intro h₁ h₂
  apply universal_iff.mpr
  intro X _ hx
  obtain ⟨Y,t,f,r,emb,hy,inj,_,cofinite⟩ := cofinite_extension hx
  have := normalized_lindelof h₁ h₂ ⟨r,inj,cofinite⟩ hy
  constructor
  simpa using emb.isLindelof_preimage (isLindelof_univ (X := Y))

theorem main : H1.{z} → H2.{z} → type_of% @OMA.S_mo_117103.main.{z} := combine

end OMA.R_mo_117103_R1

#print axioms OMA.R_mo_117103_R1.product_iff
#print axioms OMA.R_mo_117103_R1.universal_iff
#print axioms OMA.R_mo_117103_R1.of_countable_spread
#print axioms OMA.R_mo_117103_R1.main
