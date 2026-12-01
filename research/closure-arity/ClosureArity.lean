import Mathlib

open Set Filter

namespace ClosureArity

def allBut {X : Type*} {n : ℕ} (U : Fin n → Set X) (i : Fin n) : Set X :=
  ⋂ j : {j : Fin n // j ≠ i}, U j.val

def P (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ U : Fin n → Set X, (∀ i, IsOpen (U i)) →
    ∀ x, (∀ i, x ∈ closure (allBut U i)) → x ∈ closure (⋂ i, U i)

def disjointAt {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) : Prop :=
  ∃ V : Fin n → Set X, (∀ i, IsOpen (V i)) ∧
    (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧ ∀ i, x ∈ closure (V i)

/-- Failure at a point is witnessed by disjoint open sets accumulating there. -/
theorem characterization {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 0 < n) :
    P X n ↔ ∀ x : X, ¬disjointAt x n := by
  classical
  constructor
  · rintro prop x ⟨V,op,disj,hx⟩
    let U (i : Fin n) := ⋃ j : {j : Fin n // j≠i}, V j.val
    have inU {i j : Fin n} (ne : j≠i) : V j ⊆ U i :=
      subset_iUnion (fun k : {k : Fin n // k≠i} => V k.val) ⟨j,ne⟩
    have full : (⋂ i, U i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have all := mem_iInter.mp hz
      let a : Fin n := ⟨0,hn⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (all a)
      obtain ⟨k,hk⟩ := mem_iUnion.mp (all j.val)
      exact Set.disjoint_left.mp (disj k.val j.val k.2) hk hj
    have total := prop U (fun i => isOpen_iUnion (fun j => op j.val)) x (fun i =>
      closure_mono (show V i ⊆ allBut U i from fun z hz =>
        mem_iInter.mpr fun j => inU j.2.symm hz) (hx i))
    simp [full] at total
  · intro block U hU x hx
    by_contra h
    let W := (closure (⋂ i,U i))ᶜ
    have hW : IsOpen W := isClosed_closure.isOpen_compl
    let V (i : Fin n) := W ∩ allBut U i
    apply block x
    refine ⟨V,fun i => hW.inter (isOpen_iInter_of_finite (fun j => hU j.val)),?_,?_⟩
    · intro i j ne
      apply Set.disjoint_left.mpr
      intro z zi zj
      apply zi.1
      apply subset_closure
      exact mem_iInter.mpr fun k => by
        by_cases eq : k=i
        · exact mem_iInter.mp zj.2 ⟨k,eq ▸ ne⟩
        · exact mem_iInter.mp zi.2 ⟨k,eq⟩
    · intro i
      apply mem_closure_iff.mpr
      intro B hB xb
      obtain ⟨y,⟨yb,yw⟩,yi⟩ := mem_closure_iff.mp (hx i) (B ∩ W) (hB.inter hW) ⟨xb,h⟩
      exact ⟨y,yb,yw,yi⟩

/-- Countably many isolated points on each of m arms, with just one limit point. -/
inductive Fan (m : ℕ) where
  | center
  | pt (i : Fin m) (k : ℕ)
deriving DecidableEq

def trace {m : ℕ} (i : Fin m) (U : Set (Fan m)) := {k | Fan.pt i k ∈ U}

noncomputable def free : Ultrafilter ℕ := Ultrafilter.of cofinite

instance {m : ℕ} : TopologicalSpace (Fan m) where
  IsOpen U := Fan.center ∈ U → ∀ i, trace i U ∈ free
  isOpen_univ _ _ := univ_mem
  isOpen_inter U V hU hV hc i := inter_mem (hU hc.1 i) (hV hc.2 i)
  isOpen_sUnion S hS hc i := by
    obtain ⟨U,hu,hc⟩ := mem_sUnion.mp hc
    exact mem_of_superset (hS U hu hc i) (fun k hk => mem_sUnion.mpr ⟨U,hu,hk⟩)

private theorem isolated {m} (i : Fin m) (k : ℕ) : IsOpen ({Fan.pt i k} : Set (Fan m)) :=
  fun h => by cases h

private theorem mem_pt {m} {i : Fin m} {k : ℕ} {U : Set (Fan m)} :
    Fan.pt i k ∈ closure U ↔ Fan.pt i k ∈ U := by
  refine ⟨fun h => ?_,fun h => subset_closure h⟩
  obtain ⟨y,hy,yu⟩ := mem_closure_iff.mp h _ (isolated i k) rfl
  exact (mem_singleton_iff.mp hy) ▸ yu

private theorem open_compl_pt {m} (i : Fin m) (k : ℕ) :
    IsOpen ({Fan.pt i k}ᶜ : Set (Fan m)) := by
  intro _ j
  apply Ultrafilter.of_le cofinite
  apply mem_of_superset (Set.finite_singleton k).compl_mem_cofinite
  intro a ha e
  exact ha (Fan.pt.inj (mem_singleton_iff.mp e)).2

instance {m} : T2Space (Fan m) where
  t2 x y ne := by
    cases x with
    | center =>
      cases y with
      | center => contradiction
      | pt i k => exact ⟨_,_,open_compl_pt i k,isolated i k,by simp,by simp,disjoint_compl_left⟩
    | pt i k => exact ⟨_,_,isolated i k,open_compl_pt i k,by simp,by simpa using ne.symm,disjoint_compl_right⟩

/-- One arm witnesses adherence to the center for any open set. -/
theorem mem_center {m : ℕ} (hm : 0 < m) {U : Set (Fan m)} (hU : IsOpen U) :
    Fan.center ∈ closure U ↔ ∃ i, trace i U ∈ free := by
  classical
  constructor
  · intro h
    by_contra! absent
    have nc : Fan.center ∉ U := fun hu => absent ⟨0,hm⟩ (hU hu _)
    have op : IsOpen Uᶜ := fun _ i =>
      Ultrafilter.compl_mem_iff_notMem.mpr (absent i)
    obtain ⟨z,hc,hz⟩ := mem_closure_iff.mp h Uᶜ op nc
    exact hc hz
  · rintro ⟨i,hi⟩
    apply mem_closure_iff.mpr
    intro V hv hc
    obtain ⟨k,hk,hk'⟩ := free.nonempty_of_mem (inter_mem (hv hc i) hi)
    exact ⟨Fan.pt i k,hk,hk'⟩

/-- The threshold is sharp in every arity on a Hausdorff space. -/
theorem hierarchy {m n : ℕ} (hm : 0 < m) (hn : 2≤n) :
    P (Fan m) n ↔ m < n := by
  classical
  rw [characterization (by omega)]
  constructor
  · intro prop
    by_contra! le
    let arm (j : Fin n) : Set (Fan m) := range (Fan.pt (Fin.castLE le j))
    have op (j : Fin n) : IsOpen (arm j) := by
      rintro ⟨k,h⟩;cases h
    apply prop Fan.center
    refine ⟨arm,op,?_,fun j => (mem_center hm (op j)).mpr ⟨Fin.castLE le j,?_⟩⟩
    · intro i j ne
      apply Set.disjoint_left.mpr
      rintro z ⟨k,rfl⟩ ⟨l,e⟩
      exact ne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) (Fan.pt.inj e).1.symm))
    · exact mem_of_superset univ_mem (fun k _ => ⟨k,rfl⟩)
  · rintro lt x ⟨V,op,dis,hx⟩
    cases x with
    | center =>
      choose arm ha using fun j => (mem_center hm (op j)).mp (hx j)
      obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt arm (by simpa using lt)
      have hj := ha j
      rw [← eq] at hj
      obtain ⟨k,ki,kj⟩ := free.nonempty_of_mem (inter_mem (ha i) hj)
      exact Set.disjoint_left.mp (dis i j ne) ki kj
    | pt a k =>
      let i : Fin n := ⟨0,by omega⟩
      let j : Fin n := ⟨1,by omega⟩
      exact Set.disjoint_left.mp (dis i j (by intro e; have := congrArg Fin.val e; simp [i,j] at this))
        (mem_pt.mp (hx i)) (mem_pt.mp (hx j))

instance {m} : Countable (Fan m) := by
  let encode : Fan m → Option (Fin m × ℕ)
    | .center => none
    | .pt i k => some (i,k)
  apply Function.Injective.countable (f:=encode)
  rintro (⟨⟩|⟨i,k⟩) (⟨⟩|⟨j,l⟩) eq <;> simp_all [encode]

/-- A nonisolated Hausdorff point of countable character lies in the closures
of arbitrarily many disjoint open sets. -/
theorem split_point {X : Type*} [TopologicalSpace X] [T2Space X] (x : X)
    [(nhds x).IsCountablyGenerated] (acc : ¬IsOpen ({x} : Set X)) {n : ℕ} (hn : 0 < n) :
    disjointAt x n := by
  classical
  obtain ⟨B,hB,basis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  let N := {s : Set X // IsOpen s ∧ x ∈ s}
  have step (k : ℕ) (s : N) : ∃ (s' : N) (v : Set X), s'.val ⊆ s.val ∧
      v ⊆ s.val ∧ v ⊆ B k ∧ IsOpen v ∧ v.Nonempty ∧ Disjoint v s'.val := by
    let W := s.val ∩ B k
    have ow : IsOpen W := s.2.1.inter (hB k).2
    have xw : x ∈ W := ⟨s.2.2,(hB k).1⟩
    have ex : ∃ y ∈ W, x≠y := by
      by_contra! all
      have eq : W = {x} := Set.Subset.antisymm (fun y hy => (all y hy).symm) (singleton_subset_iff.mpr xw)
      exact acc (eq ▸ ow)
    obtain ⟨y,yw,xy⟩ := ex
    obtain ⟨A,C,oa,oc,xa,yc,dis⟩ := t2_separation xy
    exact ⟨⟨s.val∩A,s.2.1.inter oa,s.2.2,xa⟩,W∩C,inter_subset_left,
      fun _ hz => hz.1.1,fun _ hz => hz.1.2,ow.inter oc,⟨y,yw,yc⟩,
      dis.symm.mono inter_subset_right inter_subset_right⟩
  choose nextN patch subN subP inB op inhabited apart using step
  let W (k : ℕ) : N := Nat.rec ⟨univ,isOpen_univ,mem_univ x⟩ nextN k
  let V (k : ℕ) := patch k (W k)
  have nested : Antitone (fun k => (W k).val) := antitone_nat_of_succ_le fun k => subN k (W k)
  have separated {k l : ℕ} (kl : k<l) : Disjoint (V k) (V l) :=
    (apart k (W k)).mono_right ((subP l (W l)).trans (nested (show k+1≤l by omega)))
  let A (i : Fin n) := ⋃ k : {k : ℕ // k%n=i.val}, V k.val
  refine ⟨A,fun i => isOpen_iUnion (fun k => op k.val (W k.val)),?_,?_⟩
  · intro i j ij
    apply Set.disjoint_left.mpr
    intro z zi zj
    obtain ⟨k,hk⟩ := mem_iUnion.mp zi
    obtain ⟨l,hl⟩ := mem_iUnion.mp zj
    have ne : k.val ≠ l.val := by
      intro eq
      exact ij (Fin.ext (k.2.symm.trans ((congrArg (· % n) eq).trans l.2)))
    rcases lt_or_gt_of_ne ne with h|h
    · exact Set.disjoint_left.mp (separated h) hk hl
    · exact Set.disjoint_left.mp (separated h) hl hk
  · intro i
    apply mem_closure_iff.mpr
    intro U ou xu
    obtain ⟨j,_,hj⟩ := basis.toHasBasis.mem_iff.mp (ou.mem_nhds xu)
    let k := i.val+j*n
    have jk : j ≤ k := by dsimp [k];have := Nat.le_mul_of_pos_right j hn;omega
    have rem : k%n = i.val := by simp [k,Nat.mod_eq_of_lt i.isLt]
    obtain ⟨y,vy⟩ := inhabited k (W k)
    exact ⟨y,hj (basis.antitone jk (inB k (W k) vy)),mem_iUnion.mpr ⟨⟨k,rem⟩,vy⟩⟩

theorem first_countable_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] {n : ℕ} (hn : 2≤n) : P X n ↔ DiscreteTopology X := by
  rw [characterization (by omega)]
  constructor
  · intro h
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    by_contra acc
    exact h x (split_point x acc (by omega))
  · rintro inst x ⟨V,op,dis,hx⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have inside (k : Fin n) : x ∈ V k := by simpa [(isClosed_discrete _).closure_eq] using hx k
    exact Set.disjoint_left.mp (dis i j (by intro eq;have := congrArg Fin.val eq;simp [i,j] at this))
      (inside i) (inside j)

#print axioms characterization
#print axioms hierarchy
#print axioms first_countable_iff
end ClosureArity
