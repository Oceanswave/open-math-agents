import OMAStatements.S_mo_186652
import Mathlib

/-!
# Banakh's question on discrete families of separately continuous functions

The Baire space on a discrete alphabet handles weights whose countable power
equals their powerset size. A binary branch space with the prefix topology
handles weights bounding every smaller powerset. Induction on weights then
leaves first occurrences of powerset sizes with a strict intermediate gap.
An inclusion chain of full powerset size also suffices: first disagreement
partitions pairs into disjoint complete bipartite graphs. Their sides form
a clopen subbasis of the required weight. A second construction uses
real-valued bump functions near points with paracompact punctured neighborhoods.
-/

-- Credit: @Oceanswave
namespace OMA.R_mo_186652_R1
open TopologicalSpace OMA.S_mo_186652
universe u

theorem two_values {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (p : X → Prop) [DecidablePred p] (cl : IsClopen {x | p x}) (a b : Y) :
    Continuous (fun x => if p x then a else b) := by
  rw [continuous_def]
  intro U _
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · simp [Set.preimage,ha,hb,apply_ite]
  · convert cl.isOpen using 1
    ext x
    by_cases h : p x <;> simp [h,ha,hb]
  · convert cl.isClosed.isOpen_compl using 1
    ext x
    by_cases h : p x <;> simp [h,ha,hb]
  · have e : (fun x => if p x then a else b) ⁻¹' U = ∅ := by
      ext x
      by_cases h : p x <;> simp [h,ha,hb]
    rw [e]
    exact isOpen_empty

/-- A family of symmetric relations with clopen sections and one exceptional
diagonal value per index gives a discrete copy of the index set. -/
theorem from_sections {X I : Type u} [TopologicalSpace X] [T1Space X]
    (a b : X) (ab : a ≠ b) (point : I → X) (R : I → X → X → Prop)
    (symm : ∀ i x y, R i x y ↔ R i y x) (sectionClopen : ∀ i x, IsClopen {y | R i x y})
    (diagonal : ∀ i j, R i (point j) (point j) ↔ i ≠ j) :
    ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = Cardinal.mk I := by
  classical
  let f (i : I) : SeparatelyContinuous X := ⟨fun z => if R i z.1 z.2 then a else b,
    fun x => two_values _ (sectionClopen i x) a b,fun y => by
      simpa only [show (fun x => if R i x y then a else b) =
          (fun x => if R i y x then a else b) from funext (fun x => by rw [symm i x y])]
        using two_values _ (sectionClopen i y) a b⟩
  have atPoint (i j : I) : (f i).val (point j,point j) = (if i=j then b else a) := by
    by_cases h : i=j <;> simp [f,diagonal,h]
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have eq := congrArg (fun g : SeparatelyContinuous X => g.val (point j,point j)) e
    simp [atPoint,ne,ab] at eq
  refine ⟨Set.range f,?_, by simpa using Cardinal.mk_range_eq_of_injective inj⟩
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  obtain ⟨i,hi⟩ := z.2
  let ev (w : Set.range f) : X := w.val.val (point i,point i)
  have cont : Continuous ev := (continuous_apply (point i,point i)).comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have sing : ev ⁻¹' {a}ᶜ = {z} := by
    ext w
    obtain ⟨j,hj⟩ := w.2
    change ev w ≠ a ↔ w=z
    have ew : ev w = (if j=i then b else a) := by
      change w.val.val _ = _
      rw [← hj,atPoint]
    rw [ew]
    constructor
    · intro e
      have hji : j=i := by by_contra neq; simp [neq] at e
      exact Subtype.ext (hj.symm.trans ((congrArg f hji).trans hi))
    · rintro rfl
      have hji := inj (hj.trans hi.symm)
      simp [hji,Ne.symm ab]
  rw [← sing]
  exact isClosed_singleton.isOpen_compl.preimage cont

/-- Sequences on any discrete alphabet give one separately continuous map for
each branch. The clopen shells of first disagreement isolate the diagonal. -/
-- The Cantor-space ultrametric idea was also noted by @perturbedmuffin (note #874418).
theorem baire_family (A : Type u) [TopologicalSpace A] [DiscreteTopology A] [Nontrivial A] :
    ∃ D : Set (SeparatelyContinuous (ℕ → A)), DiscreteTopology D ∧
      Cardinal.mk D = Cardinal.mk (ℕ → A) := by
  classical
  obtain ⟨a,b,ab⟩ := exists_pair_ne A
  let shell (z : ℕ → A) (n : ℕ) := PiNat.cylinder z n \ PiNat.cylinder z (n+1)
  have cl (z : ℕ → A) (n : ℕ) : IsClopen (PiNat.cylinder z n) := by
    refine ⟨?_,PiNat.isOpen_cylinder _ _ _⟩
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi (fun _ _ => isClosed_singleton)
  have code (z x : ℕ → A) (n : ℕ) :
      x ∈ shell z n ↔ x ≠ z ∧ PiNat.firstDiff x z=n := by
    by_cases h : x=z
    · subst x
      simp [shell]
    · simp only [shell,Set.mem_sdiff,PiNat.mem_cylinder_iff_le_firstDiff h,ne_eq,h,not_false_eq_true,true_and]
      omega
  let R (z x y : ℕ → A) := ∃ n, x ∈ shell z n ∧ y ∈ shell z n
  refine from_sections (fun _ => a) (fun _ => b) (fun e => ab (congrFun e 0)) id R ?_ ?_ ?_
  · intro z x y
    simp only [R,and_comm]
  · intro z x
    by_cases hx : x=z
    · have emp : {y | R z x y} = ∅ := by ext; simp [R,code,hx]
      rw [emp]
      exact isClopen_empty
    · have er : {y | R z x y} = shell z (PiNat.firstDiff x z) := by
        ext y
        simp [R,code,hx]
        grind
      rw [er]
      exact (cl z _).diff (cl z _)
  · intro i j
    simp [R,code,ne_comm]

/-- Cylinders have cardinality at most the alphabet. Every basis needs at least
one distinct member inside each zeroth-coordinate fiber. -/
theorem baire_weight (A : Type u) [TopologicalSpace A] [DiscreteTopology A] [Infinite A] :
    HasWeight (ℕ → A) (Cardinal.mk A) := by
  classical
  have lower (B : Set (Set (ℕ → A))) (basis : IsTopologicalBasis B) :
      Cardinal.mk A ≤ Cardinal.mk B := by
    have chooseU (a : A) : ∃ U ∈ B, (fun _ : ℕ => a) ∈ U ∧ U ⊆ {x : ℕ → A | x 0=a} := by
      exact basis.exists_subset_of_mem_open (show (fun _ : ℕ => a) ∈ {x : ℕ → A | x 0=a} from rfl)
        (show IsOpen ((fun x : ℕ → A => x 0) ⁻¹' ({a} : Set A)) from
          (isOpen_discrete _).preimage (continuous_apply (A := fun _ : ℕ => A) 0))
    choose U hU hm hsub using chooseU
    let g (a : A) : B := ⟨U a,hU a⟩
    apply Cardinal.mk_le_of_injective (f := g)
    intro a b he
    have eq : U a = U b := congrArg Subtype.val he
    exact hsub b (eq ▸ hm a)
  let C := {s : Set (ℕ → A) | ∃ x n, s = PiNat.cylinder x n}
  have basis : IsTopologicalBasis C := PiNat.isTopologicalBasis_cylinders _
  let prefixSet (l : List A) := {y : ℕ → A | (List.range l.length).map y = l}
  have cover (x : ℕ → A) (n : ℕ) : prefixSet ((List.range n).map x) = PiNat.cylinder x n := by
    ext y
    simp [prefixSet,PiNat.cylinder,List.map_inj_left]
  have sub : C ⊆ Set.range prefixSet := by
    rintro _ ⟨x,n,rfl⟩
    exact ⟨_,cover x n⟩
  have upper : Cardinal.mk C ≤ Cardinal.mk A := calc
    Cardinal.mk C ≤ Cardinal.mk (Set.range prefixSet) := Cardinal.mk_le_mk_of_subset sub
    _ ≤ Cardinal.mk (List A) := Cardinal.mk_range_le
    _ = Cardinal.mk A := Cardinal.mk_list_eq_mk A
  exact ⟨⟨C,basis,le_antisymm upper (lower C basis)⟩,lower⟩


/-- In particular the full size requested by Banakh is attained whenever
κ^ℵ₀ = 2^κ, without any continuum hypothesis. -/
theorem power_case (κ : Cardinal.{u}) (hinf : Cardinal.aleph0 ≤ κ)
    (power : κ ^ Cardinal.aleph0 = 2 ^ κ) :
    ∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X κ ∧
      ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  classical
  let A := κ.out
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  have mkA : Cardinal.mk A = κ := Cardinal.mk_out _
  let : Infinite A := Cardinal.aleph0_le_mk_iff.mp (mkA ▸ hinf)
  refine ⟨ℕ → A,inferInstance,inferInstance,mkA ▸ baire_weight A,?_⟩
  obtain ⟨D,hd,card⟩ := baire_family A
  refine ⟨D,hd,card.trans ?_⟩
  simpa [Cardinal.mk_arrow,mkA] using power


theorem retract_family {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (s : X → Y) (r : Y → X) (hs : Continuous s) (hr : Continuous r)
    (inverse : Function.LeftInverse r s) (D : Set (SeparatelyContinuous X))
    [DiscreteTopology D] :
    ∃ E : Set (SeparatelyContinuous Y), DiscreteTopology E ∧ Cardinal.mk E = Cardinal.mk D := by
  let extend (d : D) : SeparatelyContinuous Y :=
    ⟨fun p => s (d.val.val (r p.1, r p.2)),
      fun x => hs.comp ((d.val.2.1 (r x)).comp hr),
      fun y => hs.comp ((d.val.2.2 (r y)).comp hr)⟩
  let restrict (e : SeparatelyContinuous Y) : SeparatelyContinuous X :=
    ⟨fun p => r (e.val (s p.1, s p.2)),
      fun x => hr.comp ((e.2.1 (s x)).comp hs),
      fun y => hr.comp ((e.2.2 (s y)).comp hs)⟩
  have cancel (d : D) : restrict (extend d) = d.val := by
    apply Subtype.ext
    funext p
    simp [restrict,extend,inverse _]
  have inj : Function.Injective extend := by
    intro a b h
    exact Subtype.ext ((cancel a).symm.trans ((congrArg restrict h).trans (cancel b)))
  let E := Set.range extend
  have cr : Continuous restrict := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    exact hr.comp ((continuous_apply _).comp continuous_subtype_val)
  let backward (e : E) : D := ⟨restrict e.val, by
    obtain ⟨d,hd⟩ := e.2
    rw [← hd,cancel]
    exact d.2⟩
  have continuous_back : Continuous backward :=
    (cr.comp continuous_subtype_val).subtype_mk _
  have injback : Function.Injective backward := by
    intro x y h
    obtain ⟨a,ha⟩ := x.2
    obtain ⟨b,hb⟩ := y.2
    have eq : restrict x.val = restrict y.val := congrArg Subtype.val h
    rw [← ha,← hb,cancel,cancel] at eq
    exact Subtype.ext (ha.symm.trans ((congrArg extend (Subtype.ext eq)).trans hb))
  refine ⟨E,?_,by simpa [E] using Cardinal.mk_range_eq_of_injective inj⟩
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  have pre : backward ⁻¹' {backward z} = {z} := by ext y; exact injback.eq_iff
  rw [← pre]
  exact (isOpen_discrete _).preimage continuous_back

/-- Adding an infinite discrete summand lets the weight be raised to any larger
infinite cardinal, preserving the original discrete family. -/
theorem weight_sum_discrete (X A : Type u) [TopologicalSpace X] [TopologicalSpace A]
    [DiscreteTopology A] [Infinite A] {weightX : Cardinal.{u}}
    (hX : HasWeight X weightX) (bound : weightX ≤ Cardinal.mk A) :
    HasWeight (X ⊕ A) (Cardinal.mk A) := by
  classical
  obtain ⟨⟨B,base,hB⟩,_⟩ := hX
  let C : Set (Set (X ⊕ A)) := (fun u => Sum.inl '' u) '' B ∪
    (fun u => Sum.inr '' u) '' (Set.range (fun a : A => {a}))
  have single : IsTopologicalBasis (Set.range (fun a : A => ({a} : Set A))) := by
    convert isTopologicalBasis_singletons A using 1
    ext U
    simp [eq_comm]
  have baseC : IsTopologicalBasis C := base.sum single
  have lower (S : Set (Set (X ⊕ A))) (basis : IsTopologicalBasis S) :
      Cardinal.mk A ≤ Cardinal.mk S := by
    have chooseU (a : A) : ∃ U ∈ S, Sum.inr a ∈ U ∧ U ⊆ {Sum.inr a} := by
      apply basis.exists_subset_of_mem_open (Set.mem_singleton _)
      simpa using (isOpenMap_inr (X := X) ({a} : Set A) (isOpen_discrete _))
    choose U mem contains sub using chooseU
    let f (a : A) : S := ⟨U a,mem a⟩
    apply Cardinal.mk_le_of_injective (f := f)
    intro a b h
    have eq : U a=U b := congrArg Subtype.val h
    exact Sum.inr.inj (sub b (eq ▸ contains a))
  have upper : Cardinal.mk C ≤ Cardinal.mk A := calc
    Cardinal.mk C ≤ Cardinal.mk ((fun u : Set X => (Sum.inl : X → X ⊕ A) '' u) '' B) +
        Cardinal.mk ((fun u : Set A => (Sum.inr : A → X ⊕ A) '' u) '' Set.range (fun a : A => {a})) :=
      Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk B + Cardinal.mk (Set.range (fun a : A => ({a} : Set A))) :=
      add_le_add Cardinal.mk_image_le Cardinal.mk_image_le
    _ ≤ Cardinal.mk A + Cardinal.mk A := add_le_add (hB ▸ bound) Cardinal.mk_range_le
    _ = Cardinal.mk A := Cardinal.add_eq_self (Cardinal.aleph0_le_mk A)
  exact ⟨⟨C,baseC,le_antisymm upper (lower C baseC)⟩,lower⟩

/-- Point versus closed-set separators extend over the other open component
by the constant value one. -/
theorem sum_tychonoff (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space X] [T35Space Y] : T35Space (X ⊕ Y) := by
  let : CompletelyRegularSpace (X ⊕ Y) := by
    constructor
    intro p K hK hp
    cases p with
    | inl x =>
      obtain ⟨f,cf,hx,one⟩ := CompletelyRegularSpace.completely_regular x (Sum.inl ⁻¹' K)
        (hK.preimage continuous_inl) hp
      refine ⟨Sum.elim f (fun _ => 1),cf.sumElim continuous_const,hx,?_⟩
      intro p hp
      cases p with
      | inl y => exact one hp
      | inr y => rfl
    | inr y =>
      obtain ⟨f,cf,hy,one⟩ := CompletelyRegularSpace.completely_regular y (Sum.inr ⁻¹' K)
        (hK.preimage continuous_inr) hp
      refine ⟨Sum.elim (fun _ => 1) f,continuous_const.sumElim cf,hy,?_⟩
      intro p hp
      cases p with
      | inl x => rfl
      | inr x => exact one hp
  exact ⟨⟩

/-- First-disagreement classes isolate each branch in any family of branches.
Only realized prefixes enter the topology and the cardinal bound. -/
theorem coded_branch_family {X J : Type u} {A : Type*} [TopologicalSpace X] [T1Space X]
    [Nontrivial X] [LinearOrder J] [WellFoundedLT J]
    (code : X → J → A) (injective : Function.Injective code)
    (cyl : ∀ i z, IsOpen {x : X | ∀ j ≤ i, code x j = code z j}) :
    ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = Cardinal.mk X := by
  classical
  let P (z : X) (i : J) (x : X) :=
    (∀ j < i, code x j=code z j) ∧ code x i ≠ code z i
  have cl (z : X) (i : J) : IsClopen {x | P z i x} := by
    have stable (x y : X) (same : ∀ j ≤ i, code y j = code x j) : P z i y ↔ P z i x := by
      dsimp [P]
      simp only [same i le_rfl]
      constructor <;> rintro ⟨before,ne⟩
      · exact ⟨fun j hj => (same j hj.le).symm.trans (before j hj),ne⟩
      · exact ⟨fun j hj => (same j hj.le).trans (before j hj),ne⟩
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      apply Filter.mem_of_superset ((cyl i x).mem_nhds (fun _ _ => rfl))
      exact fun y hy hp => hx ((stable x y hy).mp hp)
    · apply isOpen_iff_mem_nhds.mpr
      intro x hx
      apply Filter.mem_of_superset ((cyl i x).mem_nhds (fun _ _ => rfl))
      exact fun y hy => (stable x y hy).mpr hx
  have existsFirst (z x : X) (ne : x ≠ z) : ∃ i, P z i x := by
    let dif := {j : J | code x j ≠ code z j}
    have non : dif.Nonempty := by
      by_contra h
      exact ne (injective (funext (fun j => by by_contra hj; exact h ⟨j,hj⟩)))
    let i := wellFounded_lt.min dif non
    refine ⟨i,?_,wellFounded_lt.min_mem dif non⟩
    intro j hj
    by_contra h
    exact hj.not_ge (wellFounded_lt.min_le (show j ∈ dif from h))
  have unique {z x : X} {i j : J} (hi : P z i x) (hj : P z j x) : i=j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (hi.2 (hj.1 i lt)).elim
    · exact eq
    · exact (hj.2 (hi.1 j gt)).elim
  let R (z x y : X) := ∃ i, P z i x ∧ P z i y
  obtain ⟨a,b,ab⟩ := exists_pair_ne X
  refine from_sections a b ab id R ?_ ?_ ?_
  · intro i x y
    simp only [R,and_comm]
  · intro z x
    by_cases h : x=z
    · subst x
      have eq : {y | R z z y} = ∅ := by ext; simp [R,P]
      rw [eq]
      exact isClopen_empty
    · obtain ⟨i,hi⟩ := existsFirst z x h
      have eq : {y | R z x y} = {y | P z i y} := by
        ext y
        exact ⟨fun ⟨j,hj,hy⟩ => unique hj hi ▸ hy,fun hy => ⟨i,hi,hy⟩⟩
      rw [eq]
      exact cl z i
  · intro z x
    constructor
    · rintro ⟨i,hi,_⟩ rfl
      exact hi.2 rfl
    · intro ne
      obtain ⟨i,hi⟩ := existsFirst z x ne.symm
      exact ⟨i,hi,hi⟩

/-- A family of two-to-κ distinct well-ordered branches on a tree with at
most κ realized prefix cylinders suffices for Banakh's question at κ.
The alphabet and the height of the tree may vary. -/
theorem from_tree {X J : Type u} {A : Type*} [Nontrivial X] [LinearOrder J] [WellFoundedLT J]
    (κ : Cardinal.{u}) (inf : Cardinal.aleph0 ≤ κ) (size : Cardinal.mk X = 2^κ)
    (code : X → J → A) (injective : Function.Injective code)
    (small : Cardinal.mk {U : Set X | ∃ (i : J) (z : X),
      U = {x | ∀ j ≤ i, code x j=code z j}} ≤ κ) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y κ ∧
      ∃ D : Set (SeparatelyContinuous Y), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  classical
  let C (i : J) (z : X) := {x : X | ∀ j ≤ i, code x j=code z j}
  let cells := {U : Set X | ∃ i z, U=C i z}
  let B := insert (∅ : Set X) cells
  let full := insert (Set.univ : Set X) B
  let top : TopologicalSpace X := generateFrom B
  have reflC (i : J) (x : X) : x ∈ C i x := fun _ _ => rfl
  have nest {i j : J} {x y z : X} (ij : i ≤ j) (zj : z ∈ C j y) (zi : z ∈ C i x) :
      C j y ⊆ C i x := by
    intro w hw a ha
    exact (hw a (ha.trans ij)).trans ((zj a (ha.trans ij)).symm.trans (zi a ha))
  have cellB (i : J) (z : X) : C i z ∈ B :=
    Set.mem_insert_of_mem _ (show C i z ∈ cells from ⟨i,z,rfl⟩)
  have base : IsTopologicalBasis full := by
    apply isTopologicalBasis_of_subbasis_of_inter (r := B) rfl
    rintro U (rfl | ⟨i,x,rfl⟩) V hV
    · simp [B]
    rcases hV with rfl | ⟨j,y,rfl⟩
    · simp [B]
    by_cases inter : (C i x ∩ C j y).Nonempty
    · obtain ⟨z,hzi,hzj⟩ := inter
      rcases le_total i j with le | le
      · rw [Set.inter_eq_right.mpr (nest le hzj hzi)]
        exact cellB j y
      · rw [Set.inter_eq_left.mpr (nest le hzi hzj)]
        exact cellB i x
    · rw [Set.not_nonempty_iff_eq_empty.mp inter]
      exact Set.mem_insert _ _
  have op (i : J) (x : X) : IsOpen (C i x) := isOpen_generateFrom_of_mem (cellB i x)
  have cl (i : J) (z : X) : IsClopen (C i z) := by
    refine ⟨isOpen_compl_iff.mp ?_,op i z⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset ((op i x).mem_nhds (reflC i x))
    intro y hy hz
    exact hx (nest le_rfl hy hz (reflC i x))
  let : T1Space X := by
    apply t1Space_iff_exists_open.mpr
    intro x y ne
    obtain ⟨i,hi⟩ : ∃ i, code x i ≠ code y i := by
      by_contra! same
      exact ne (injective (funext same))
    exact ⟨C i x,op i x,reflC i x,fun h => hi (h i le_rfl).symm⟩
  let : CompletelyRegularSpace X := by
    apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
    apply base.isTopologicalBasis_of_exists_subset (fun U h => h.isOpen)
    rintro U h x hx
    refine ⟨U,?_,hx,Set.Subset.rfl⟩
    rcases h with rfl | rfl | ⟨i,z,rfl⟩
    · exact isClopen_univ
    · exact isClopen_empty
    · exact cl i z
  have regular : T35Space X := ⟨⟩
  have inc {F : Set (Set X)} (hF : Cardinal.mk F ≤ κ) (s : Set X) :
      Cardinal.mk ↥(insert s F) ≤ κ := (Cardinal.mk_insert_le).trans <|
        le_trans (add_le_add hF (Cardinal.one_le_aleph0.trans inf)) (Cardinal.add_eq_self inf).le
  have fullBound : Cardinal.mk full ≤ κ := inc (inc small _) _
  let sizes := {w : Cardinal.{u} | ∃ B : Set (Set X), IsTopologicalBasis B ∧ Cardinal.mk B = w}
  have witness : Cardinal.mk full ∈ sizes := ⟨full,base,rfl⟩
  let w := sInf sizes
  have minimum : HasWeight X w := ⟨csInf_mem ⟨_,witness⟩,
    fun B hB => csInf_le (OrderBot.bddBelow _) (show Cardinal.mk B ∈ sizes from ⟨B,hB,rfl⟩)⟩
  have wle : w ≤ κ := (minimum.2 full base).trans fullBound
  let T := κ.out
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  have card : Cardinal.mk T = κ := Cardinal.mk_out _
  let : Infinite T := Cardinal.aleph0_le_mk_iff.mp (card ▸ inf)
  refine ⟨X ⊕ T,inferInstance,sum_tychonoff X T,?_,?_⟩
  · rw [← card]
    exact weight_sum_discrete X T minimum (card ▸ wle)
  · obtain ⟨D,disc,cardD⟩ := coded_branch_family code injective op
    let r : X ⊕ T → X := Sum.elim id (fun _ => Classical.arbitrary X)
    have cont : Continuous r := continuous_id.sumElim continuous_const
    obtain ⟨E,discreteE,cardE⟩ := retract_family (Sum.inl : X → X ⊕ T) r continuous_inl cont
      (fun _ => rfl) D
    exact ⟨E,discreteE,cardE.trans (cardD.trans size)⟩

/-- A point-finite cover of all unordered pairs by complete bipartite graphs
yields separately continuous functions isolated by diagonal evaluations. -/
theorem from_finite_bipartitions {X I : Type u} [Nontrivial X] (κ : Cardinal.{u})
    (inf : Cardinal.aleph0 ≤ κ) (size : Cardinal.mk X = 2^κ) (small : Cardinal.mk I ≤ κ)
    (side : I → Bool → Set X) (disj : ∀ i, Disjoint (side i false) (side i true))
    (separates : ∀ x y : X, x ≠ y → ∃ i, ∃ b : Bool, x ∈ side i b ∧ y ∈ side i (!b))
    (finite : ∀ x y : X, {i | ∃ b : Bool, x ∈ side i b ∧ y ∈ side i (!b)}.Finite) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y κ ∧
      ∃ D : Set (SeparatelyContinuous Y), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  classical
  let Idx := I × Bool × Bool
  let gen (i : Idx) : Set X := if i.2.2 then (side i.1 i.2.1)ᶜ else side i.1 i.2.1
  let top : TopologicalSpace X := generateFrom (Set.range gen)
  have op (i : Idx) : IsOpen (gen i) := isOpen_generateFrom_of_mem ⟨i,rfl⟩
  have cl (i : I) (b : Bool) : IsClopen (side i b) := by
    exact ⟨isOpen_compl_iff.mp (by simpa [gen] using op (i,b,true)),
      by simpa [gen] using op (i,b,false)⟩
  have split (i : I) (b : Bool) {x : X} (h : x ∈ side i b) : x ∉ side i (!b) := by
    cases b with
    | false => exact Set.disjoint_left.mp (disj i) h
    | true => exact Set.disjoint_left.mp (disj i).symm h
  let : T1Space X := by
    apply t1Space_iff_exists_open.mpr
    intro x y ne
    obtain ⟨i,b,hx,hy⟩ := separates x y ne
    exact ⟨side i b,(cl i b).isOpen,hx,fun h => split i b h hy⟩
  let full := (fun F : Set (Set X) => ⋂₀ F) '' {F | F.Finite ∧ F ⊆ Set.range gen}
  have base : IsTopologicalBasis full := isTopologicalBasis_of_subbasis rfl
  let : CompletelyRegularSpace X := by
    apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
    apply base.isTopologicalBasis_of_exists_subset (fun U h => h.isOpen)
    rintro U ⟨F,⟨finite,sub⟩,rfl⟩ x hx
    have allClopen (V : Set X) (h : V ∈ F) : IsClopen V := by
      obtain ⟨⟨i,b,c⟩,rfl⟩ := sub h
      cases c <;> simp only [gen, Bool.false_eq_true, if_false, if_true]
      · exact cl i b
      · exact (cl i b).compl
    exact ⟨_,⟨isClosed_sInter (fun V h => (allClopen V h).isClosed),
      finite.isOpen_sInter (fun V h => (allClopen V h).isOpen)⟩,hx,Set.Subset.rfl⟩
  have regular : T35Space X := ⟨⟩
  have represent (F : Finset (Set X)) (sub : ∀ V ∈ F, V ∈ Set.range gen) :
      ∃ K : Finset Idx, K.image gen = F := by
    induction F using Finset.induction_on with
    | empty => exact ⟨∅,rfl⟩
    | insert V F _ ih =>
      obtain ⟨i,rfl⟩ := sub V (Finset.mem_insert_self ..)
      obtain ⟨K,eq⟩ := ih (fun U h => sub U (Finset.mem_insert_of_mem h))
      exact ⟨insert i K, by rw [Finset.image_insert,eq]⟩
  let realize (K : Finset Idx) : Set X := ⋂₀ (↑(K.image gen) : Set (Set X))
  have subfull : full ⊆ Set.range realize := by
    rintro U ⟨F,⟨finite,sub⟩,rfl⟩
    obtain ⟨K,e⟩ := represent finite.toFinset (fun V h => sub (finite.mem_toFinset.mp h))
    exact ⟨K,by unfold realize; rw [e,finite.coe_toFinset]⟩
  have idxBound : Cardinal.mk Idx ≤ κ := by
    have two : (2 : Cardinal.{u}) ≤ κ := (by norm_num : (2 : Cardinal.{u}) ≤ Cardinal.aleph0).trans inf
    calc Cardinal.mk Idx = Cardinal.mk I * (2 * 2) := by simp [Idx]; norm_num
         _ ≤ κ * (κ * κ) := mul_le_mul' small (mul_le_mul' two two)
         _ = κ := by rw [Cardinal.mul_eq_self inf,Cardinal.mul_eq_self inf]
  have finiteBound : Cardinal.mk (Finset Idx) ≤ κ :=
    (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans <|
      (Cardinal.mk_list_le_max Idx).trans (max_le inf idxBound)
  have fullBound : Cardinal.mk full ≤ κ := (Cardinal.mk_le_mk_of_subset subfull).trans
    (Cardinal.mk_range_le.trans finiteBound)
  let Opp (z : X) (i : I) (x : X) := ∃ b : Bool, z ∈ side i b ∧ x ∈ side i (!b)
  have clOpp (z : X) (i : I) : IsClopen {x | Opp z i x} := by
    by_cases l : z ∈ side i false
    · have h : z ∉ side i true := split i false l
      simpa [Opp,Bool.exists_bool,l,h] using cl i true
    by_cases r : z ∈ side i true
    · simpa [Opp,Bool.exists_bool,l,r] using cl i false
    · simpa [Opp,Bool.exists_bool,l,r] using (isClopen_empty : IsClopen (∅ : Set X))
  have apart (z : X) (i : I) : ¬ Opp z i z := fun ⟨b,h,h'⟩ => split i b h h'
  let R (z x y : X) := ∃ i, Opp z i x ∧ Opp z i y
  obtain ⟨a,b,ab⟩ := exists_pair_ne X
  have fam : ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = Cardinal.mk X := by
    refine from_sections a b ab id R ?_ ?_ ?_
    · intro z x y
      simp only [R,and_comm]
    · intro z x
      let active := {i : I | Opp z i x}
      have eq : {y | R z x y} = ⋃ i ∈ active, {y | Opp z i y} := by
        ext y
        simp [R,active]
      rw [eq]
      exact ⟨(finite z x).isClosed_biUnion (fun i _ => (clOpp z i).isClosed),
        isOpen_biUnion (fun i _ => (clOpp z i).isOpen)⟩
    · intro z x
      constructor
      · rintro ⟨i,h,_⟩ rfl
        exact apart z i h
      · intro ne
        obtain ⟨i,hi⟩ := separates z x ne
        exact ⟨i,hi,hi⟩
  let sizes := {w : Cardinal.{u} | ∃ B : Set (Set X), IsTopologicalBasis B ∧ Cardinal.mk B = w}
  have witness : Cardinal.mk full ∈ sizes := ⟨full,base,rfl⟩
  let w := sInf sizes
  have minimum : HasWeight X w := ⟨csInf_mem ⟨_,witness⟩,
    fun B hB => csInf_le (OrderBot.bddBelow _) (show Cardinal.mk B ∈ sizes from ⟨B,hB,rfl⟩)⟩
  have wle : w ≤ κ := (minimum.2 full base).trans fullBound
  let T := κ.out
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  have card : Cardinal.mk T = κ := Cardinal.mk_out _
  let : Infinite T := Cardinal.aleph0_le_mk_iff.mp (card ▸ inf)
  refine ⟨X ⊕ T,inferInstance,sum_tychonoff X T,?_,?_⟩
  · rw [← card]
    exact weight_sum_discrete X T minimum (card ▸ wle)
  · obtain ⟨D,disc,cardD⟩ := fam
    let r : X ⊕ T → X := Sum.elim id (fun _ => Classical.arbitrary X)
    have cont : Continuous r := continuous_id.sumElim continuous_const
    obtain ⟨E,discreteE,cardE⟩ := retract_family (Sum.inl : X → X ⊕ T) r continuous_inl cont
      (fun _ => rfl) D
    exact ⟨E,discreteE,cardE.trans (cardD.trans size)⟩


theorem from_bipartitions {X I : Type u} [Nontrivial X] (κ : Cardinal.{u})
    (inf : Cardinal.aleph0 ≤ κ) (size : Cardinal.mk X = 2^κ) (small : Cardinal.mk I ≤ κ)
    (side : I → Bool → Set X) (disj : ∀ i, Disjoint (side i false) (side i true))
    (sep : ∀ x y : X, x ≠ y →
      ∃! i, ∃ b : Bool, x ∈ side i b ∧ y ∈ side i (!b)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y κ ∧
      ∃ D : Set (SeparatelyContinuous Y), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  refine from_finite_bipartitions κ inf size small side disj
    (fun x y ne => (sep x y ne).exists) ?_
  intro x y
  by_cases eq : x=y
  · subst y
    apply Set.Finite.subset Set.finite_empty
    rintro i ⟨b,h,h'⟩
    cases b with
    | false => exact Set.disjoint_left.mp (disj i) h h'
    | true => exact Set.disjoint_left.mp (disj i).symm h h'
  · obtain ⟨i,hi,unique⟩ := sep x y eq
    exact (Set.finite_singleton i).subset (fun j hj => unique j hj)

/-- An inclusion chain of 2^κ distinct subsets of κ supplies the required
space. Membership at the least distinguishing coordinate partitions the
pairs into at most κ complete bipartite graphs. -/
theorem from_chain {X J : Type u} [Nontrivial X] [LinearOrder J] [WellFoundedLT J]
    (κ : Cardinal.{u}) (inf : Cardinal.aleph0 ≤ κ) (size : Cardinal.mk X = 2^κ)
    (small : Cardinal.mk J ≤ κ) (code : X → Set J) (inj : Function.Injective code)
    (chain : ∀ x y, code x ⊆ code y ∨ code y ⊆ code x) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y κ ∧
      ∃ D : Set (SeparatelyContinuous Y), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  classical
  let Before (i : J) (x y : X) := ∀ j < i, j ∈ code x ↔ j ∈ code y
  have rev {i : J} {x y : X} (h : Before i x y) : Before i y x :=
    fun j hj => (h j hj).symm
  let low (i : J) := {x : X | i ∉ code x ∧ ∃ y, i ∈ code y ∧ Before i x y}
  let high (i : J) := {x : X | i ∈ code x ∧ ∃ y, i ∉ code y ∧ Before i x y}
  let side (i : J) (b : Bool) := if b then high i else low i
  have subset {i : J} {x y : X} (hx : i ∉ code x) (hy : i ∈ code y) : code x ⊆ code y :=
    (chain x y).resolve_right (fun h => hx (h hy))
  have agree {i : J} {x y : X} (hx : x ∈ low i) (hy : y ∈ high i) : Before i x y := by
    obtain ⟨out,upper,up,hu⟩ := hx
    obtain ⟨inside,lower,down,hl⟩ := hy
    intro j hj
    exact ⟨fun h => subset out inside h,
      fun h => (hu j hj).mpr (subset down up ((hl j hj).mp h))⟩
  have witness {i : J} {x y : X} (h : Before i x y)
      (d : ¬ (i ∈ code x ↔ i ∈ code y)) :
      ∃ b, x ∈ side i b ∧ y ∈ side i (!b) := by
    by_cases hx : i ∈ code x
    · have hy : i ∉ code y := fun hy => d (iff_of_true hx hy)
      exact ⟨true,⟨hx,y,hy,h⟩,⟨hy,x,hx,rev h⟩⟩
    · have hy : i ∈ code y := by by_contra bad; exact d (iff_of_false hx bad)
      exact ⟨false,⟨hx,y,hy,h⟩,⟨hy,x,hx,rev h⟩⟩
  refine from_bipartitions κ inf size small side (fun i => ?_) (fun x y ne => ?_)
  · exact Set.disjoint_left.mpr fun x hx hy => hx.1 hy.1
  · let diff := {j : J | ¬ (j ∈ code x ↔ j ∈ code y)}
    have non : diff.Nonempty := by
      by_contra h
      exact ne (inj (Set.ext (fun j => by by_contra e; exact h ⟨j,e⟩)))
    let i := wellFounded_lt.min diff non
    have hi : i ∈ diff := wellFounded_lt.min_mem diff non
    have prior : Before i x y := by
      intro j hj
      by_contra e
      exact hj.not_ge (wellFounded_lt.min_le (show j ∈ diff from e))
    refine ⟨i,witness prior hi,?_⟩
    rintro j ⟨b,hx,hy⟩
    have facts : Before j x y ∧ j ∈ diff := by
      cases b with
      | false =>
        change x ∈ low j at hx
        change y ∈ high j at hy
        exact ⟨agree hx hy,fun eq => hx.1 (eq.mpr hy.1)⟩
      | true =>
        change x ∈ high j at hx
        change y ∈ low j at hy
        exact ⟨rev (agree hy hx),fun eq => hy.1 (eq.mp hx.1)⟩
    exact le_antisymm (le_of_not_gt (fun h => hi (facts.1 i h))) (wellFounded_lt.min_le facts.2)

/-- The topology of bounded prefixes has the required weight whenever there
are at most κ binary strings at every proper initial segment. -/
theorem bounded_prefix_case (κ : Cardinal.{u}) (inf : Cardinal.aleph0 ≤ κ)
    (smallPowers : ∀ c : Cardinal.{u}, c < κ → 2^c ≤ κ) :
    ∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X κ ∧
      ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  classical
  let J := κ.ord.ToType
  have mkJ : Cardinal.mk J = κ := Cardinal.mk_ord_toType κ
  let : Infinite J := Cardinal.aleph0_le_mk_iff.mp (mkJ ▸ inf)
  let X := J → Bool
  let C (i : J) (z : X) := {x : X | ∀ j ≤ i, x j=z j}
  let cells := {U : Set X | ∃ i z, U=C i z}
  let B := insert (∅ : Set X) cells
  let full := insert (Set.univ : Set X) B
  let top : TopologicalSpace X := generateFrom B
  have reflC (i : J) (x : X) : x ∈ C i x := fun _ _ => rfl
  have nest {i j : J} {x y z : X} (ij : i ≤ j) (zj : z ∈ C j y) (zi : z ∈ C i x) :
      C j y ⊆ C i x := by
    intro w hw a ha
    exact (hw a (ha.trans ij)).trans ((zj a (ha.trans ij)).symm.trans (zi a ha))
  have cellB (i : J) (z : X) : C i z ∈ B :=
    Set.mem_insert_of_mem _ (show C i z ∈ cells from ⟨i,z,rfl⟩)
  have base : IsTopologicalBasis full := by
    apply isTopologicalBasis_of_subbasis_of_inter (r := B) rfl
    rintro U (rfl | ⟨i,x,rfl⟩) V hV
    · simp [B]
    rcases hV with rfl | ⟨j,y,rfl⟩
    · simp [B]
    by_cases inter : (C i x ∩ C j y).Nonempty
    · obtain ⟨z,hzi,hzj⟩ := inter
      rcases le_total i j with le | le
      · rw [Set.inter_eq_right.mpr (nest le hzj hzi)]
        exact cellB j y
      · rw [Set.inter_eq_left.mpr (nest le hzi hzj)]
        exact cellB i x
    · rw [Set.not_nonempty_iff_eq_empty.mp inter]
      exact Set.mem_insert _ _
  have op (i : J) (x : X) : IsOpen (C i x) := isOpen_generateFrom_of_mem (cellB i x)
  have cl (i : J) (z : X) : IsClopen (C i z) := by
    refine ⟨isOpen_compl_iff.mp ?_,op i z⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset ((op i x).mem_nhds (reflC i x))
    intro y hy hz
    exact hx (nest le_rfl hy hz (reflC i x))
  let : T1Space X := by
    apply t1Space_iff_exists_open.mpr
    intro x y ne
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! same
      exact ne (funext same)
    exact ⟨C i x,op i x,reflC i x,fun h => hi (h i le_rfl).symm⟩
  let : CompletelyRegularSpace X := by
    apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
    apply base.isTopologicalBasis_of_exists_subset (fun U h => h.isOpen)
    rintro U h x hx
    refine ⟨U,?_,hx,Set.Subset.rfl⟩
    rcases h with rfl | rfl | ⟨i,z,rfl⟩
    · exact isClopen_univ
    · exact isClopen_empty
    · exact cl i z
  have regular : T35Space X := ⟨⟩
  have lower (S : Set (Set X)) (basis : IsTopologicalBasis S) : κ ≤ Cardinal.mk S := by
    let mark (i : J) : X := fun j => decide (i=j)
    have pick (i : J) : ∃ U ∈ S, mark i ∈ U ∧ U ⊆ C i (mark i) :=
      basis.exists_subset_of_mem_open (reflC i _) (op i _)
    choose U hm hx hsub using pick
    let f (i : J) : S := ⟨U i,hm i⟩
    rw [← mkJ]
    apply Cardinal.mk_le_of_injective (f := f)
    intro i j he
    have eq : U i = U j := congrArg Subtype.val he
    have hj := hsub j (eq ▸ hx i) j le_rfl
    simpa [mark] using hj
  let Node := (i : J) × (Set.Iic i → Bool)
  have cardNode : Cardinal.mk Node ≤ κ := calc
    Cardinal.mk Node = Cardinal.sum (fun i : J => Cardinal.mk (Set.Iic i → Bool)) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : J => κ) := Cardinal.sum_le_sum _ _ (fun i => by
      have seg : Cardinal.mk (Set.Iic i) < κ := by
        simpa only [mkJ] using Cardinal.mk_Iic_lt i (by simp [J]) (mkJ ▸ inf)
      simpa [Cardinal.mk_arrow] using smallPowers _ seg)
    _ = κ := by rw [Cardinal.sum_const',mkJ,Cardinal.mul_eq_self inf]
  let realize (p : Node) : Set X := {x | ∀ j : Set.Iic p.1, x j=p.2 j}
  have sub : cells ⊆ Set.range realize := by
    rintro U ⟨i,z,rfl⟩
    refine ⟨⟨i,fun j => z j⟩,?_⟩
    ext x
    exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.2⟩
  have countCells := (Cardinal.mk_le_mk_of_subset sub).trans (Cardinal.mk_range_le.trans cardNode)
  have inc {F : Set (Set X)} (hF : Cardinal.mk F ≤ κ) (s : Set X) :
      Cardinal.mk ↥(insert s F) ≤ κ := (Cardinal.mk_insert_le).trans <|
        le_trans (add_le_add hF (Cardinal.one_le_aleph0.trans inf)) (Cardinal.add_eq_self inf).le
  refine ⟨X,top,regular,⟨⟨full,base,le_antisymm (inc (inc countCells _) _) (lower full base)⟩,lower⟩,?_⟩
  obtain ⟨D,hd,card⟩ := coded_branch_family (X := X) (J := J) (A := Bool) id Function.injective_id
    (fun i z => (cl i z).isOpen)
  exact ⟨D,hd,card.trans (by simp [X,mkJ])⟩

open Set Filter Function Topology

/-- When deletion of z is paracompact, a point-finite family of bumps on the
whole space vanishes at z and attains one at each other point. -/
theorem punctured_bumps {X : Type u} [TopologicalSpace X] [T2Space X] (z : X)
    [ParacompactSpace {x : X // x ≠ z}] :
    ∃ b : {x : X // x ≠ z} → X → ℝ,
      (∀ i, Continuous (b i)) ∧ (∀ i, b i z = 0) ∧
      (∀ x, {i | b i x ≠ 0}.Finite) ∧ (∀ x, x ≠ z → ∃ i, b i x = 1) := by
  classical
  let P := {x : X // x ≠ z}
  have sep (i : P) := t2_separation i.property
  choose U V openU openV memU memV apart using sep
  let cover (i : P) : Set P := Subtype.val ⁻¹' U i
  obtain ⟨c,sub⟩ := BumpCovering.exists_isSubordinate (isClosed_univ : IsClosed (univ : Set P))
    cover (fun i => (openU i).preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x,memU x⟩)
  let b (i : P) (x : X) : ℝ := if h : x ≠ z then c i ⟨x,h⟩ else 0
  have atPoint (i : P) (x : P) : b i x.val = c i x := dif_pos x.property
  have atZ (i : P) : b i z = 0 := dif_neg (not_ne_iff.mpr rfl)
  refine ⟨b,?_,atZ,?_,?_⟩
  · intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases eq : x = z
    · subst x
      apply (continuousAt_congr (g := fun _ : X => (0:ℝ)) ?_).mpr continuousAt_const
      filter_upwards [(openV i).mem_nhds (memV i)] with y hy
      by_cases h : y ≠ z
      · rw [show b i y = c i ⟨y,h⟩ from atPoint i ⟨y,h⟩]
        by_contra ne
        have mem : (⟨y,h⟩ : P) ∈ tsupport (c i) := subset_closure ne
        exact Set.disjoint_left.mp (apart i) (sub i mem) hy
      · exact (not_ne_iff.mp h) ▸ atZ i
    · have op : IsOpen {y : X | y ≠ z} := isClosed_singleton.isOpen_compl
      apply op.continuousOn_iff.mp _ eq
      apply continuousOn_iff_continuous_domRestrict.mpr
      simpa only [Set.domRestrict_def,atPoint] using (c i).continuous
  · intro x
    by_cases eq : x=z
    · subst x
      simp [atZ]
    · exact (c.point_finite ⟨x,eq⟩).subset (fun i hi => by
        change c i ⟨x,eq⟩ ≠ 0
        rwa [← atPoint i ⟨x,eq⟩])
  · intro x hx
    obtain ⟨i,hi⟩ := c.eventuallyEq_one' ⟨x,hx⟩ (mem_univ _)
    exact ⟨i,(atPoint i ⟨x,hx⟩).trans hi.self_of_nhds⟩

/-- A real-valued separately continuous kernel vanishes at (z,z) and is at
least one at every other diagonal point. -/
theorem diagonal_kernel {X : Type u} [TopologicalSpace X] [T2Space X] (z : X)
    [ParacompactSpace {x : X // x ≠ z}] :
    ∃ k : X → X → ℝ, (∀ x, Continuous (k x)) ∧ (∀ y, Continuous (fun x => k x y)) ∧
      k z z = 0 ∧ ∀ x, x ≠ z → 1 ≤ k x x := by
  classical
  obtain ⟨b,cont,zero,finite,one⟩ := punctured_bumps z
  let k (x y : X) : ℝ := ∑ᶠ i, b i x * b i y
  have row (x : X) : Continuous (k x) := by
    let F := (finite x).toFinset
    have eq : k x = fun y => ∑ i ∈ F, b i x * b i y := by
      funext y
      apply finsum_eq_sum_of_support_subset
      intro i hi
      exact (finite x).mem_toFinset.mpr (fun e => hi (by simp [e]))
    rw [eq]
    exact continuous_finsetSum F (fun i _ => continuous_const.mul (cont i))
  refine ⟨k,row,?_,?_,?_⟩
  · intro y
    simpa only [k,mul_comm] using row y
  · simp [k,zero]
  · intro x hx
    obtain ⟨i,hi⟩ := one x hx
    have fin : (support (fun j => b j x * b j x)).Finite :=
      (finite x).subset (fun j hj e => hj (by simp [e]))
    have le := single_le_finsum i fin (fun j => mul_self_nonneg (b j x))
    simpa only [k,hi,one_mul] using le

/-- A diagonal kernel on an open neighborhood gives a kernel on the whole space. -/
theorem extend_kernel {X : Type u} [TopologicalSpace X] [CompletelyRegularSpace X]
    {U : Set X} (op : IsOpen U) (z : U) (k : U → U → ℝ)
    (row : ∀ x, Continuous (k x)) (col : ∀ y, Continuous (fun x => k x y))
    (zero : k z z = 0) (away : ∀ x, x ≠ z → 1 ≤ k x x) :
    ∃ K : X → X → ℝ, (∀ x, Continuous (K x)) ∧ (∀ y, Continuous (fun x => K x y)) ∧
      K z z = 0 ∧ ∀ x, x ≠ z.val → 1 ≤ K x x := by
  classical
  obtain ⟨f,cf,hz,hout⟩ := CompletelyRegularSpace.completely_regular_isOpen z.val U op z.property
  let t (x : X) : ℝ := f x
  have ct : Continuous t := continuous_subtype_val.comp cf
  have outside (x : X) (h : x ∉ U) : t x = 1 := congrArg Subtype.val (hout h)
  let w (x : X) := max (1-2*t x) 0
  have cw : Continuous w := (continuous_const.sub (continuous_const.mul ct)).max continuous_const
  let ext (g : U → ℝ) (x : X) : ℝ := if h : x ∈ U then w x * g ⟨x,h⟩ else 0
  have ce (g : U → ℝ) (cg : Continuous g) : Continuous (ext g) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · apply op.continuousOn_iff.mp _ hx
      apply continuousOn_iff_continuous_domRestrict.mpr
      have eq : U.domRestrict (ext g) = fun y : U => w y * g y :=
        funext (fun y => dif_pos y.property)
      rw [eq]
      exact (cw.comp continuous_subtype_val).mul cg
    · apply (continuousAt_congr (g := fun _ : X => (0:ℝ)) ?_).mpr continuousAt_const
      have near : {y : X | 1/2 < t y} ∈ 𝓝 x :=
        (isOpen_lt continuous_const ct).mem_nhds (by change 1/2<t x; rw [outside x hx]; norm_num)
      filter_upwards [near] with y hy
      have wy : w y = 0 := max_eq_right (by change 1-2*t y ≤ 0; change 1/2<t y at hy; linarith)
      by_cases h : y ∈ U <;> simp [ext,h,wy]
  let core (x y : X) : ℝ := if hx : x ∈ U then w x * ext (k ⟨x,hx⟩) y else 0
  have rc (x : X) : Continuous (core x) := by
    by_cases h : x ∈ U
    · rw [show core x = (fun y => w x * ext (k ⟨x,h⟩) y) from funext (fun _ => dif_pos h)]
      exact continuous_const.mul (ce _ (row ⟨x,h⟩))
    · simpa only [core,dif_neg h] using (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  have cc (y : X) : Continuous (fun x => core x y) := by
    by_cases h : y ∈ U
    · have eq : (fun x => core x y) = fun x => w y * ext (fun a => k a ⟨y,h⟩) x := by
        funext x
        by_cases hx : x ∈ U <;> simp [core,ext,h,hx]
        ring
      rw [eq]
      exact continuous_const.mul (ce _ (col ⟨y,h⟩))
    · have eq : (fun x => core x y) = fun _ => 0 := by
        funext x
        by_cases hx : x ∈ U <;> simp [core,ext,h,hx]
      rw [eq]
      exact continuous_const
  let K (x y : X) := 2*(core x y+(1-w x)*(1-w y))
  refine ⟨K,fun x => continuous_const.mul ((rc x).add (continuous_const.mul (continuous_const.sub cw))),
    fun y => continuous_const.mul ((cc y).add ((continuous_const.sub cw).mul continuous_const)),?_,?_⟩
  · have tz : t z.val = 0 := congrArg Subtype.val hz
    simp [K,core,ext,z.property,zero,w,tz]
  · intro x ne
    by_cases hx : x ∈ U
    · have ge := away ⟨x,hx⟩ (fun e => ne (congrArg Subtype.val e))
      have prod := mul_nonneg (sq_nonneg (w x)) (sub_nonneg.mpr ge)
      simp only [K,core,ext,dif_pos hx]
      nlinarith [sq_nonneg (2*w x-1)]
    · have wx : w x=0 := by norm_num [w,outside x hx]
      simp [K,core,hx,wx]

/-- Adding a second-countable summand to an infinite-weight space preserves its weight. -/
theorem sum_weight (X A : Type u) [TopologicalSpace X] [TopologicalSpace A]
    [SecondCountableTopology A] {κ : Cardinal.{u}} (inf : Cardinal.aleph0 ≤ κ)
    (weight : HasWeight X κ) : HasWeight (X ⊕ A) κ := by
  obtain ⟨⟨B,base,cardB⟩,lower⟩ := weight
  obtain ⟨C,count,_,baseC⟩ := TopologicalSpace.exists_countable_basis A
  let BC := (fun U : Set X => (Sum.inl : X → X ⊕ A) '' U) '' B ∪
    (fun U : Set A => (Sum.inr : A → X ⊕ A) '' U) '' C
  have baseBC : IsTopologicalBasis BC := base.sum baseC
  have lowerSum (S : Set (Set (X ⊕ A))) (basis : IsTopologicalBasis S) : κ ≤ Cardinal.mk S :=
    (lower _ (basis.isInducing (Topology.IsEmbedding.inl (X := X) (Y := A)).isInducing)).trans
      Cardinal.mk_image_le
  have upper : Cardinal.mk BC ≤ κ := calc
    _ ≤ _ := Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk B + Cardinal.mk C := add_le_add Cardinal.mk_image_le Cardinal.mk_image_le
    _ ≤ κ + κ := add_le_add cardB.le ((Cardinal.mk_le_aleph0_iff.mpr count.to_subtype).trans inf)
    _ = κ := Cardinal.add_eq_self inf
  exact ⟨⟨BC,baseBC,le_antisymm upper (lowerSum BC baseBC)⟩,lowerSum⟩

/-- Each center with paracompact complement contributes one isolated member.
The real summand receives the values of the constructed functions. -/
theorem kernel_family (X : Type u) [TopologicalSpace X] (S : Set X)
    (kernels : ∀ z : S, ∃ k : X → X → ℝ, (∀ x, Continuous (k x)) ∧
      (∀ y, Continuous (fun x => k x y)) ∧ k z.val z.val = 0 ∧ ∀ x, x ≠ z.val → 1 ≤ k x x) :
    ∃ D : Set (SeparatelyContinuous (X ⊕ ULift.{u} ℝ)),
      DiscreteTopology D ∧ Cardinal.mk D = Cardinal.mk S := by
  classical
  let Y := X ⊕ ULift.{u} ℝ
  choose k row col zero away using kernels
  let r (z : S) : Y → X := Sum.elim id (fun _ => z.val)
  have cr (z : S) : Continuous (r z) := continuous_id.sumElim continuous_const
  let val (a : ℝ) : Y := Sum.inr (ULift.up a)
  have cv : Continuous val := continuous_inr.comp continuous_uliftUp
  let f (z : S) : SeparatelyContinuous Y := ⟨fun v => val (k z (r z v.1) (r z v.2)),
    fun x => cv.comp ((row z (r z x)).comp (cr z)),fun y => cv.comp ((col z (r z y)).comp (cr z))⟩
  let W : Set Y := Sum.inr '' (ULift.down ⁻¹' Set.Iio (1:ℝ))
  have op : IsOpen W := isOpenMap_inr _ (isOpen_Iio.preimage continuous_uliftDown)
  have test (z t : S) : (f z).val (Sum.inl t.val,Sum.inl t.val) ∈ W ↔ z=t := by
    have mem (a : ℝ) : val a ∈ W ↔ a < 1 := by
      constructor
      · rintro ⟨v,h,eq⟩
        have same : v = ULift.up a := Sum.inr.inj eq
        subst v
        exact h
      · exact fun h => ⟨ULift.up a,h,rfl⟩
    change val (k z t.val t.val) ∈ W ↔ z=t
    rw [mem]
    constructor
    · intro lt
      by_contra ne
      exact lt.not_ge (away z t.val (fun e => ne (Subtype.ext e.symm)))
    · rintro rfl
      rw [zero z]
      norm_num
  have inj : Function.Injective f := by
    intro z t eq
    apply (test z t).mp
    rw [eq]
    exact (test t t).mpr rfl
  refine ⟨Set.range f,?_,by simpa using Cardinal.mk_range_eq_of_injective inj⟩
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro p
  obtain ⟨t,ht⟩ := p.property
  let ev (w : Set.range f) := w.val.val (Sum.inl t.val,Sum.inl t.val)
  have ce : Continuous ev := (continuous_apply _).comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have eq : ev ⁻¹' W = {p} := by
    ext w
    obtain ⟨z,hz⟩ := w.property
    change w.val.val _ ∈ W ↔ w=p
    rw [← hz,test]
    exact ⟨fun e => Subtype.ext (hz.symm.trans ((congrArg f e).trans ht)),
      fun e => inj (hz.trans ((congrArg Subtype.val e).trans ht.symm))⟩
  rw [← eq]
  exact op.preimage ce

/-- It suffices for each center to have *some* open neighborhood whose
puncture is paracompact. The ambient space and the other punctures can vary. -/
theorem banakh_of_local_punctures {κ : Cardinal.{u}} (inf : Cardinal.aleph0 ≤ κ)
    (X : Type u) [TopologicalSpace X] [T35Space X] (weight : HasWeight X κ)
    (S : Set X) (size : Cardinal.mk S = 2^κ)
    (localP : ∀ z ∈ S, ∃ (U : Set X) (_ : IsOpen U) (h : z ∈ U),
      ParacompactSpace {x : U // x ≠ (⟨z,h⟩ : U)}) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y κ ∧
      ∃ D : Set (SeparatelyContinuous Y), DiscreteTopology D ∧ Cardinal.mk D = 2^κ := by
  let : SecondCountableTopology (ULift.{u} ℝ) := (Homeomorph.ulift :
    ULift.{u} ℝ ≃ₜ ℝ).isInducing.secondCountableTopology
  obtain ⟨D,hd,hD⟩ := kernel_family X S (fun z => by
    obtain ⟨U,op,h,p⟩ := localP z.val z.property
    let t : U := ⟨z.val,h⟩
    obtain ⟨k,r,c,zero,away⟩ := @diagonal_kernel U _ _ t p
    exact extend_kernel op t k r c zero away)
  exact ⟨X ⊕ ULift.{u} ℝ,inferInstance,sum_tychonoff _ _,sum_weight _ _ inf weight,D,hd,hD.trans size⟩


/-- A discrete family passes to a larger weight on which the powerset size stays constant. -/
def H1 : Prop := ∀ (small large : Cardinal.{u}), Cardinal.aleph0 ≤ small → small ≤ large →
    (2 : Cardinal.{u}) ^ small = 2 ^ large →
    (∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X small ∧
      ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ small) →
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y large ∧
      ∃ E : Set (SeparatelyContinuous Y), DiscreteTopology E ∧ Cardinal.mk E = 2 ^ large

/-- Construct a witness for first-occurrence weights with an intermediate powerset gap. -/
def H2 : Prop := ∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ →
      κ ^ Cardinal.aleph0 < 2 ^ κ →
      (∀ c : Cardinal.{u}, Cardinal.aleph0 ≤ c → c < κ → (2 : Cardinal.{u})^c < 2^κ) →
      (∃ c : Cardinal.{u}, Cardinal.aleph0 ≤ c ∧ c < κ ∧ κ < 2^c ∧ (2 : Cardinal.{u})^c < 2^κ) →
      ¬ (∃ F : Set (Set κ.ord.ToType), Cardinal.mk F = 2^κ ∧
        ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
      ¬ (∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X κ ∧
        ∃ S : Set X, Cardinal.mk S = 2^κ ∧
          ∀ z ∈ S, ∃ (U : Set X) (_ : IsOpen U) (h : z ∈ U),
            ParacompactSpace {x : U // x ≠ (⟨z,h⟩ : U)}) →
      ∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X κ ∧
        ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ

theorem main : H1.{u} → H2.{u} → type_of% @OMA.S_mo_186652.main.{u} := by
  intro transfer remaining κ
  induction κ using WellFoundedLT.induction with | ind κ ih
  intro inf
  by_cases earlier : ∃ c : Cardinal.{u}, Cardinal.aleph0 ≤ c ∧ c < κ ∧ (2 : Cardinal)^c=2^κ
  · obtain ⟨c,hc,hck,same⟩ := earlier
    exact transfer c κ hc hck.le same (ih c hck hc)
  have first (c : Cardinal.{u}) (hc : Cardinal.aleph0 ≤ c) (lt : c<κ) : (2 : Cardinal)^c < 2^κ :=
    lt_of_le_of_ne (Cardinal.power_le_power_left (by norm_num) lt.le)
      (fun eq => earlier ⟨c,hc,lt,eq⟩)
  by_cases metric : κ^Cardinal.aleph0=2^κ
  · exact power_case κ inf metric
  by_cases bounded : ∀ c : Cardinal.{u}, c<κ → 2^c ≤ κ
  · exact bounded_prefix_case κ inf bounded
  push Not at bounded
  obtain ⟨c,lt,big⟩ := bounded
  have hc : Cardinal.aleph0 ≤ c := by
    by_contra! fin
    have finitePow : (2 : Cardinal)^c < Cardinal.aleph0 :=
      Cardinal.power_lt_aleph0 (by norm_num) fin
    exact (big.trans finitePow).not_ge inf
  have bound : κ^Cardinal.aleph0 ≤ 2^κ := calc
    κ^Cardinal.aleph0 ≤ ((2 : Cardinal)^κ)^Cardinal.aleph0 :=
      Cardinal.power_le_power_right (Cardinal.cantor κ).le
    _ = 2^κ := by rw [← Cardinal.power_mul,Cardinal.mul_eq_left inf inf Cardinal.aleph0_ne_zero]
  by_cases largeChain : ∃ F : Set (Set κ.ord.ToType), Cardinal.mk F = 2^κ ∧
        ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A
  · obtain ⟨F,size,linear⟩ := largeChain
    let : Infinite F := Cardinal.aleph0_le_mk_iff.mp
      (size ▸ inf.trans (Cardinal.cantor κ).le)
    exact from_chain κ inf size (Cardinal.mk_ord_toType κ).le
      (fun A : F => A.val) Subtype.val_injective (fun A B => linear A A.property B B.property)
  by_cases punctures : ∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X κ ∧
        ∃ S : Set X, Cardinal.mk S = 2^κ ∧
          ∀ z ∈ S, ∃ (U : Set X) (_ : IsOpen U) (h : z ∈ U),
            ParacompactSpace {x : U // x ≠ (⟨z,h⟩ : U)}
  · obtain ⟨X,top,reg,wt,S,size,localP⟩ := punctures
    exact banakh_of_local_punctures inf X wt S size localP
  exact remaining κ inf (lt_of_le_of_ne bound metric) first ⟨c,hc,lt,big,first c hc lt⟩ largeChain punctures

end OMA.R_mo_186652_R1

namespace BanakhWeightTransfer
open TopologicalSpace OMA.S_mo_186652
universe u

theorem retract_family {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (s : X → Y) (r : Y → X) (hs : Continuous s) (hr : Continuous r)
    (inverse : Function.LeftInverse r s) (D : Set (SeparatelyContinuous X))
    [DiscreteTopology D] :
    ∃ E : Set (SeparatelyContinuous Y), DiscreteTopology E ∧ Cardinal.mk E = Cardinal.mk D := by
  let extend (d : D) : SeparatelyContinuous Y :=
    ⟨fun p => s (d.val.val (r p.1, r p.2)),
      fun x => hs.comp ((d.val.2.1 (r x)).comp hr),
      fun y => hs.comp ((d.val.2.2 (r y)).comp hr)⟩
  let restrict (e : SeparatelyContinuous Y) : SeparatelyContinuous X :=
    ⟨fun p => r (e.val (s p.1, s p.2)),
      fun x => hr.comp ((e.2.1 (s x)).comp hs),
      fun y => hr.comp ((e.2.2 (s y)).comp hs)⟩
  have cancel (d : D) : restrict (extend d) = d.val := by
    apply Subtype.ext
    funext p
    simp [restrict,extend,inverse _]
  have inj : Function.Injective extend := by
    intro a b h
    exact Subtype.ext ((cancel a).symm.trans ((congrArg restrict h).trans (cancel b)))
  let E := Set.range extend
  have cr : Continuous restrict := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    exact hr.comp ((continuous_apply _).comp continuous_subtype_val)
  let backward (e : E) : D := ⟨restrict e.val, by
    obtain ⟨d,hd⟩ := e.2
    rw [← hd,cancel]
    exact d.2⟩
  have continuous_back : Continuous backward :=
    (cr.comp continuous_subtype_val).subtype_mk _
  have injback : Function.Injective backward := by
    intro x y h
    obtain ⟨a,ha⟩ := x.2
    obtain ⟨b,hb⟩ := y.2
    have eq : restrict x.val = restrict y.val := congrArg Subtype.val h
    rw [← ha,← hb,cancel,cancel] at eq
    exact Subtype.ext (ha.symm.trans ((congrArg extend (Subtype.ext eq)).trans hb))
  refine ⟨E,?_,by simpa [E] using Cardinal.mk_range_eq_of_injective inj⟩
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  have pre : backward ⁻¹' {backward z} = {z} := by ext y; exact injback.eq_iff
  rw [← pre]
  exact (isOpen_discrete _).preimage continuous_back

/-- Adding an infinite discrete summand lets the weight be raised to any larger
infinite cardinal, preserving the original discrete family. -/
theorem weight_sum_discrete (X A : Type u) [TopologicalSpace X] [TopologicalSpace A]
    [DiscreteTopology A] [Infinite A] {weightX : Cardinal.{u}}
    (hX : HasWeight X weightX) (bound : weightX ≤ Cardinal.mk A) :
    HasWeight (X ⊕ A) (Cardinal.mk A) := by
  classical
  obtain ⟨⟨B,base,hB⟩,_⟩ := hX
  let C : Set (Set (X ⊕ A)) := (fun u => Sum.inl '' u) '' B ∪
    (fun u => Sum.inr '' u) '' (Set.range (fun a : A => {a}))
  have single : IsTopologicalBasis (Set.range (fun a : A => ({a} : Set A))) := by
    convert isTopologicalBasis_singletons A using 1
    ext U
    simp [eq_comm]
  have baseC : IsTopologicalBasis C := base.sum single
  have lower (S : Set (Set (X ⊕ A))) (basis : IsTopologicalBasis S) :
      Cardinal.mk A ≤ Cardinal.mk S := by
    have chooseU (a : A) : ∃ U ∈ S, Sum.inr a ∈ U ∧ U ⊆ {Sum.inr a} := by
      apply basis.exists_subset_of_mem_open (Set.mem_singleton _)
      simpa using (isOpenMap_inr (X := X) ({a} : Set A) (isOpen_discrete _))
    choose U mem contains sub using chooseU
    let f (a : A) : S := ⟨U a,mem a⟩
    apply Cardinal.mk_le_of_injective (f := f)
    intro a b h
    have eq : U a=U b := congrArg Subtype.val h
    exact Sum.inr.inj (sub b (eq ▸ contains a))
  have upper : Cardinal.mk C ≤ Cardinal.mk A := calc
    Cardinal.mk C ≤ Cardinal.mk ((fun u : Set X => (Sum.inl : X → X ⊕ A) '' u) '' B) +
        Cardinal.mk ((fun u : Set A => (Sum.inr : A → X ⊕ A) '' u) '' Set.range (fun a : A => {a})) :=
      Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk B + Cardinal.mk (Set.range (fun a : A => ({a} : Set A))) :=
      add_le_add Cardinal.mk_image_le Cardinal.mk_image_le
    _ ≤ Cardinal.mk A + Cardinal.mk A := add_le_add (hB ▸ bound) Cardinal.mk_range_le
    _ = Cardinal.mk A := Cardinal.add_eq_self (Cardinal.aleph0_le_mk A)
  exact ⟨⟨C,baseC,le_antisymm upper (lower C baseC)⟩,lower⟩

/-- Point versus closed-set separators extend over the other open component
by the constant value one. -/
theorem sum_tychonoff (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space X] [T35Space Y] : T35Space (X ⊕ Y) := by
  let : CompletelyRegularSpace (X ⊕ Y) := by
    constructor
    intro p K hK hp
    cases p with
    | inl x =>
      obtain ⟨f,cf,hx,one⟩ := CompletelyRegularSpace.completely_regular x (Sum.inl ⁻¹' K)
        (hK.preimage continuous_inl) hp
      refine ⟨Sum.elim f (fun _ => 1),cf.sumElim continuous_const,hx,?_⟩
      intro p hp
      cases p with
      | inl y => exact one hp
      | inr y => rfl
    | inr y =>
      obtain ⟨f,cf,hy,one⟩ := CompletelyRegularSpace.completely_regular y (Sum.inr ⁻¹' K)
        (hK.preimage continuous_inr) hp
      refine ⟨Sum.elim (fun _ => 1) f,continuous_const.sumElim cf,hy,?_⟩
      intro p hp
      cases p with
      | inl x => rfl
      | inr x => exact one hp
  exact ⟨⟩

/-- A solution at a smaller infinite weight solves every larger weight with
the same powerset cardinal. -/
theorem plateau {small large : Cardinal.{u}} (inf : Cardinal.aleph0 ≤ small)
    (le : small ≤ large) (same : (2 : Cardinal.{u})^small = 2^large)
    (sol : ∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X small ∧
      ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = 2^small) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ HasWeight Y large ∧
      ∃ E : Set (SeparatelyContinuous Y), DiscreteTopology E ∧ Cardinal.mk E = 2^large := by
  classical
  obtain ⟨X,topX,reg,weight,D,discreteD,hD⟩ := sol
  have ne : Nonempty X := by
    by_contra! empty
    let : IsEmpty X := empty
    have zero := weight.2 ∅ (isTopologicalBasis_empty.mpr empty)
    have bad : Cardinal.aleph0 ≤ (0 : Cardinal.{u}) := by simpa using inf.trans zero
    exact Cardinal.aleph0_pos.not_ge bad
  let A := large.out
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  have card : Cardinal.mk A = large := Cardinal.mk_out _
  let : Infinite A := Cardinal.aleph0_le_mk_iff.mp (card ▸ inf.trans le)
  refine ⟨X ⊕ A,inferInstance,sum_tychonoff X A,?_,?_⟩
  · rw [← card]
    exact weight_sum_discrete X A weight (card ▸ le)
  · let r : X ⊕ A → X := Sum.elim id (fun _ => Classical.choice ne)
    have cont : Continuous r := continuous_id.sumElim continuous_const
    obtain ⟨E,hE,cE⟩ := retract_family (Sum.inl : X → X ⊕ A) r continuous_inl cont
      (fun _ => rfl) D
    exact ⟨E,hE,cE.trans (hD.trans same)⟩

end BanakhWeightTransfer


namespace BanakhWeightTransfer
universe u

/-- The remaining cardinal case alone suffices. Padding by a discrete summand
proves the transfer hypothesis in every common universe. -/
theorem remaining_suffices (h : OMA.R_mo_186652_R1.H2.{u}) :
    type_of% @OMA.S_mo_186652.main.{u} := by
  apply OMA.R_mo_186652_R1.main.{u} _ h
  intro small large inf le same witness
  exact plateau inf le same witness

#print axioms remaining_suffices
end BanakhWeightTransfer
