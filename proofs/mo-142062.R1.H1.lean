import OMAReductions.R_mo_142062_R1
import Mathlib

/-! A uniform bounded search over finite permutation representations, with a primitive-recursive table enumeration and word evaluator. -/

namespace FinitePermutationSearch
abbrev Letter := ℕ × Bool
abbrev Table := List ℕ × List ℕ
abbrev Assignment := List Table

/-- All words of a fixed length over a finite alphabet, retaining the order
of the supplied alphabet for an explicit primitive recursive enumeration. -/
def rows {α : Type} (alphabet : List α) (n : ℕ) : List (List α) :=
  n.rec [[]] fun _ prev ↦ prev.flatMap (fun t ↦ alphabet.map (fun x ↦ x :: t))

theorem mem_rows {α : Type} {alphabet : List α} {l : List α} {n : ℕ} :
    l ∈ rows alphabet n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ alphabet := by
  induction n generalizing l with
  | zero => cases l <;> simp [rows]
  | succ n ih =>
    cases l with
    | nil => simp [rows,List.mem_flatMap]
    | cons x xs =>
      change x :: xs ∈ (rows alphabet n).flatMap _ ↔ _
      simp [List.mem_flatMap, ih, and_assoc, and_left_comm, and_comm]

theorem rows_prim {α : Type} [Primcodable α] : Primrec₂ (@rows α) := by
  unfold rows
  apply Primrec.nat_rec (g := fun (a : List α) (p : ℕ × List (List α)) ↦ p.2.flatMap (fun t ↦ a.map (fun x ↦ x::t))) (Primrec.const [[]])
  apply Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
  apply Primrec.list_map (Primrec.fst.comp Primrec.fst)
  exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

/-- The lookup defaults matter only for inputs outside the encoded alphabet. -/
def step (p : Assignment) (letter : Letter) (x : ℕ) : ℕ :=
  let pair := p.getD letter.1 ([],[])
  (cond letter.2 pair.1 pair.2).getD x 0

def eval (p : Assignment) (word : List Letter) (x : ℕ) : ℕ :=
  word.foldr (step p) x

theorem step_prim : Primrec fun q : Assignment × Letter × ℕ ↦ step q.1 q.2.1 q.2.2 := by
  let pair := fun q : Assignment × Letter × ℕ ↦ q.1.getD q.2.1.1 ([],[])
  have hpair : Primrec pair := (Primrec.list_getD _).comp .fst (Primrec.fst.comp (Primrec.fst.comp .snd))
  apply (Primrec.list_getD 0).comp _ (Primrec.snd.comp .snd)
  exact Primrec.cond (Primrec.snd.comp (Primrec.fst.comp .snd)) (Primrec.fst.comp hpair) (Primrec.snd.comp hpair)

theorem eval_prim : Primrec fun q : Assignment × List Letter × ℕ ↦ eval q.1 q.2.1 q.2.2 := by
  unfold eval
  apply Primrec.list_foldr (h := fun q p ↦ step q.1 p.1 p.2) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  exact step_prim.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)

/-- Enumerate forward and inverse rows independently; the finite validity
test below discards pairs that fail an inverse law. -/
def tablePairs (k : ℕ) : List Table :=
  let R := rows (List.range k) k
  R.flatMap (fun a ↦ R.map (fun b ↦ (a,b)))

def candidates (n k : ℕ) : List Assignment := rows (tablePairs k) n

def Valid (n k : ℕ) (p : Assignment) : Prop :=
  ∀ i ∈ List.range n, ∀ x ∈ List.range k, ∀ sign ∈ [false,true],
    step p (i,sign) x < k ∧ step p (i,!sign) (step p (i,sign) x) = x

def Fixes (p : Assignment) (k : ℕ) (w : List Letter) : Prop :=
  ∀ x ∈ List.range k, eval p w x = x

def Pass (B n : ℕ) (r w : List Letter) : Prop :=
  ∀ k ∈ List.range (B+1), ∀ p ∈ candidates n k,
    Valid n k p → Fixes p k r → Fixes p k w

def Represents {n k : ℕ} (p : Assignment) (f : Fin n → Equiv.Perm (Fin k)) : Prop :=
  ∀ (i : Fin n) (x : Fin k) (s : Bool),
    step p (i.val,s) x.val = ((cond s (f i) (f i)⁻¹) x).val

theorem perm_of_valid {n k : ℕ} {p : Assignment} (h : Valid n k p) :
    ∃ f : Fin n → Equiv.Perm (Fin k), Represents p f := by
  have get (i : Fin n) (x : Fin k) (s : Bool) := h i.val (List.mem_range.mpr i.isLt)
    x.val (List.mem_range.mpr x.isLt) s (by cases s <;> simp)
  let f : Fin n → Equiv.Perm (Fin k) := fun i ↦
    { toFun := fun x ↦ ⟨_,(get i x true).1⟩
      invFun := fun x ↦ ⟨_,(get i x false).1⟩
      left_inv := fun x ↦ Fin.ext (get i x true).2
      right_inv := fun x ↦ Fin.ext (get i x false).2 }
  exact ⟨f,fun i x s ↦ by cases s <;> rfl⟩

def encodePerms {n k : ℕ} (f : Fin n → Equiv.Perm (Fin k)) : Assignment :=
  List.ofFn fun i ↦ (List.ofFn (fun x ↦ ((f i) x).val),List.ofFn (fun x ↦ ((f i).symm x).val))

theorem encode_mem {n k : ℕ} (f : Fin n → Equiv.Perm (Fin k)) :
    encodePerms f ∈ candidates n k := by
  apply mem_rows.mpr
  refine ⟨by simp [encodePerms], ?_⟩
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  apply List.mem_flatMap.mpr
  have row (g : Equiv.Perm (Fin k)) :
      List.ofFn (fun x ↦ (g x).val) ∈ rows (List.range k) k := by
    refine mem_rows.mpr ⟨by simp, ?_⟩
    intro j hj
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hj
    exact List.mem_range.mpr (g x).isLt
  exact ⟨_,row (f i),List.mem_map.mpr ⟨_,row (f i).symm,rfl⟩⟩

theorem represents_encode {n k : ℕ} (f : Fin n → Equiv.Perm (Fin k)) :
    Represents (encodePerms f) f := by
  intro i x s
  cases s <;> simp [encodePerms,step,List.getD_eq_getElem?_getD]

theorem valid_of_represents {n k : ℕ} {p : Assignment} {f : Fin n → Equiv.Perm (Fin k)}
    (h : Represents p f) : Valid n k p := by
  intro i hi x hx s _
  let j : Fin n := ⟨i,List.mem_range.mp hi⟩
  let y : Fin k := ⟨x,List.mem_range.mp hx⟩
  rw [h j y s]
  refine ⟨Fin.isLt _,?_⟩
  rw [h j _ (!s)]
  cases s <;> simp [y]

theorem eval_represents {n k : ℕ} {p : Assignment} {f : Fin n → Equiv.Perm (Fin k)}
    (h : Represents p f) (w : List (Fin n × Bool)) (x : Fin k) :
    eval p (w.map (fun a ↦ (a.1.val,a.2))) x.val =
      ((FreeGroup.lift f (FreeGroup.mk w)) x).val := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons]
    change step p (a.1.val,a.2) (eval p (w.map _) x.val) = _
    rw [ih]
    exact h _ _ _

theorem fixes_iff {n k : ℕ} {p : Assignment} {f : Fin n → Equiv.Perm (Fin k)}
    (h : Represents p f) (w : List (Fin n × Bool)) :
    Fixes p k (w.map (fun a ↦ (a.1.val,a.2))) ↔ FreeGroup.lift f (FreeGroup.mk w) = 1 := by
  constructor
  · intro hf
    ext x
    rw [← eval_represents h]
    exact hf _ (List.mem_range.mpr x.isLt)
  · intro hf x hx
    let y : Fin k := ⟨x,List.mem_range.mp hx⟩
    change eval p _ y.val = y.val
    rw [eval_represents h,hf]
    rfl

theorem pass_iff (B n : ℕ) (r w : List (Fin n × Bool)) :
    Pass B n (r.map fun a ↦ (a.1.val,a.2)) (w.map fun a ↦ (a.1.val,a.2)) ↔
    ∀ k ≤ B, ∀ φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k),
      φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1 := by
  constructor
  · intro hp k hk φ hr
    let f := FreeGroup.lift.symm φ
    have rep := represents_encode f
    have he : FreeGroup.lift f = φ := FreeGroup.lift.apply_symm_apply φ
    rw [← he] at hr ⊢
    exact (fixes_iff rep w).mp (hp k (List.mem_range.mpr (by omega)) _ (encode_mem f)
      (valid_of_represents rep) ((fixes_iff rep r).mpr hr))
  · intro hp k hk p _ valid hr
    obtain ⟨f,rep⟩ := perm_of_valid valid
    exact (fixes_iff rep w).mpr (hp k (by simpa using hk) (FreeGroup.lift f) ((fixes_iff rep r).mp hr))

private theorem finite_forall {A T : Type} [Primcodable A] [Primcodable T]
    {L : A → List T} {R : A → T → Prop} (hl : Primrec L) (hr : PrimrecRel R) :
    PrimrecPred (fun a ↦ ∀ t ∈ L a, R a t) := by
  have h : PrimrecRel (fun t a ↦ R a t) := hr.comp Primrec.snd Primrec.fst
  exact h.forall_mem_list.comp hl Primrec.id

private theorem prim_imp {A : Type} [Primcodable A] {p q : A → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ by tauto

theorem candidates_prim : Primrec₂ candidates := by
  have oneRow : Primrec fun k ↦ rows (List.range k) k := rows_prim.comp Primrec.list_range Primrec.id
  have pairs : Primrec tablePairs := by
    apply Primrec.list_flatMap oneRow
    apply Primrec.list_map (oneRow.comp Primrec.fst)
    exact (Primrec.snd.comp Primrec.fst).pair Primrec.snd
  exact rows_prim.comp (pairs.comp Primrec.snd) Primrec.fst

private theorem runStep {A : Type} [Primcodable A] {p : A → Assignment} {i x : A → ℕ} {s : A → Bool}
    (hp : Primrec p) (hi : Primrec i) (hs : Primrec s) (hx : Primrec x) :
    Primrec (fun a ↦ step (p a) (i a,s a) (x a)) :=
  step_prim.comp (hp.pair ((hi.pair hs).pair hx))

private theorem inverseTest {A : Type} [Primcodable A] {p : A → Assignment} {i x k : A → ℕ}
    {s : A → Bool} (hp : Primrec p) (hi : Primrec i) (hx : Primrec x) (hk : Primrec k) (hs : Primrec s) :
    PrimrecPred (fun a ↦ step (p a) (i a,s a) (x a) < k a ∧
      step (p a) (i a,!(s a)) (step (p a) (i a,s a) (x a)) = x a) := by
  have h := runStep hp hi hs hx
  exact (Primrec.nat_lt.comp h hk).and
    (Primrec.eq.comp (runStep hp hi (Primrec.not.comp hs) h) hx)

private theorem valid_prim {A : Type} [Primcodable A] {p : A → Assignment} {n k : A → ℕ}
    (hp : Primrec p) (hn : Primrec n) (hk : Primrec k) : PrimrecPred fun a ↦ Valid (n a) (k a) (p a) := by
  unfold Valid
  apply finite_forall (Primrec.list_range.comp hn)
  apply finite_forall (Primrec.list_range.comp (hk.comp Primrec.fst))
  apply finite_forall (Primrec.const [false,true])
  let base : ((A × ℕ) × ℕ) × Bool → A := fun q ↦ q.1.1.1
  have hb : Primrec base := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact inverseTest (hp.comp hb) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) (hk.comp hb) Primrec.snd

private theorem fixes_prim {A : Type} [Primcodable A] {p : A → Assignment} {k : A → ℕ}
    {w : A → List Letter} (hp : Primrec p) (hk : Primrec k) (hw : Primrec w) :
    PrimrecPred fun a ↦ Fixes (p a) (k a) (w a) := by
  unfold Fixes
  apply finite_forall (Primrec.list_range.comp hk)
  exact Primrec.eq.comp (eval_prim.comp ((hp.comp Primrec.fst).pair
    ((hw.comp Primrec.fst).pair Primrec.snd))) Primrec.snd

theorem pass_prim : PrimrecPred (fun q : ℕ × ℕ × List Letter × List Letter ↦
    Pass q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold Pass
  apply finite_forall (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
  have hn := @Primrec.fst ℕ (List Letter × List Letter) _ _
  apply finite_forall (candidates_prim.comp (hn.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  let base : (((ℕ × ℕ × List Letter × List Letter) × ℕ) × Assignment) → ℕ × List Letter × List Letter :=
    fun q ↦ q.1.1.2
  have hb : Primrec base := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk := @Primrec.snd (ℕ × ℕ × List Letter × List Letter) ℕ _ _ |>.comp
    (@Primrec.fst ((ℕ × ℕ × List Letter × List Letter) × ℕ) Assignment _ _)
  exact prim_imp (valid_prim Primrec.snd (Primrec.fst.comp hb) hk)
    (prim_imp (fixes_prim Primrec.snd hk (Primrec.fst.comp (Primrec.snd.comp hb)))
      (fixes_prim Primrec.snd hk (Primrec.snd.comp (Primrec.snd.comp hb))))

end FinitePermutationSearch

namespace FinitePermutationSearch

instance (n k : ℕ) (p : Assignment) : Decidable (Valid n k p) := by
  unfold Valid
  infer_instance
instance (p : Assignment) (k : ℕ) (w : List Letter) : Decidable (Fixes p k w) := by
  unfold Fixes
  infer_instance
instance (B n : ℕ) (r w : List Letter) : Decidable (Pass B n r w) := by
  unfold Pass
  infer_instance

def test (B : ℕ) (data : ℕ × List Letter × List Letter) : Bool :=
  decide (Pass B data.1 data.2.1 data.2.2)

theorem computable_test : Computable₂ test := pass_prim.decide.to_comp

theorem test_correct (B n : ℕ) (r w : List (Fin n × Bool)) :
    test B (n,r.map fun a ↦ (a.1.val,a.2),w.map fun a ↦ (a.1.val,a.2)) = true ↔
    ∀ k ≤ B, ∀ φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k),
      φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1 := by
  simp only [test,decide_eq_true_eq]
  exact pass_iff B n r w

end FinitePermutationSearch


theorem OMA.solution : OMA.R_mo_142062_R1.H1 := by
  exact ⟨FinitePermutationSearch.test, FinitePermutationSearch.computable_test,
    FinitePermutationSearch.test_correct⟩
