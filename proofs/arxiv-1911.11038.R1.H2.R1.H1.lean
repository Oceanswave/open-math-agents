import OMAReductions.R_arxiv_1911_11038_R1_H2_R1

/-! Exact recurrences for counting strict subpartitions with a given set of missing parts. -/
namespace PartitionDeficit
open Finset

def ground (n : ℕ) := Icc 1 n

def allowed (a μ : Finset ℕ) (j : ℕ) : Prop :=
  ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (a.filter (x ≤ ·)).card + j

instance (a μ : Finset ℕ) (j : ℕ) : Decidable (allowed a μ j) := by
  unfold allowed
  infer_instance

def rejected (a μ : Finset ℕ) (j : ℕ) := if allowed a μ j then 0 else 1

def countBad (n : ℕ) (M : Finset ℕ) (j : ℕ) : ℕ :=
  ∑ μ ∈ (ground n).powerset, rejected (ground n \ M) μ j

lemma ground_succ (n : ℕ) : ground (n+1) = insert (n+1) (ground n) := by
  ext x
  simp [ground]
  omega

lemma bounded {n : ℕ} {a : Finset ℕ} (ha : a ⊆ ground n) {x : ℕ} (hx : x ∈ a) : x ≤ n :=
  (mem_Icc.mp (ha hx)).2

lemma above (s : Finset ℕ) {n : ℕ} (hs : s ⊆ ground n) :
    s.filter (n+1 ≤ ·) = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro x hx
  have := bounded hs hx
  omega

lemma filter_new (n : ℕ) (a : Finset ℕ) (ha : a ⊆ ground n) (x : ℕ) (hx : x ≤ n+1) :
    ((insert (n+1) a).filter (x ≤ ·)).card = (a.filter (x ≤ ·)).card + 1 := by
  have hn : n+1 ∉ a := fun h => Nat.not_succ_le_self _ (bounded ha h)
  simp [filter_insert,hx,hn]

lemma allow_absent {n : ℕ} {a μ : Finset ℕ} (ha : a ⊆ ground n) (hμ : μ ⊆ ground n) (j : ℕ) :
    allowed (insert (n+1) a) μ j ↔ allowed a μ (j+1) := by
  unfold allowed
  have h (x) (hx : x ∈ μ) := filter_new n a ha x ((bounded hμ hx).trans (Nat.le_succ n))
  constructor <;> intro H x hx <;> specialize H x hx
  · rw [h x hx] at H
    omega
  · rw [h x hx]
    omega

lemma allow_both {n : ℕ} {a μ : Finset ℕ} (ha : a ⊆ ground n) (hμ : μ ⊆ ground n) (j : ℕ) :
    allowed (insert (n+1) a) (insert (n+1) μ) j ↔ allowed a μ j := by
  constructor
  · intro H x hx
    have h := H x (mem_insert_of_mem hx)
    have b := (bounded hμ hx).trans (Nat.le_succ n)
    rw [filter_new n a ha x b,filter_new n μ hμ x b] at h
    omega
  · intro H x hx
    rcases mem_insert.mp hx with rfl|hx
    · simp only [filter_new n a ha _ le_rfl,filter_new n μ hμ _ le_rfl,above a ha,above μ hμ]
      omega
    · have b := (bounded hμ hx).trans (Nat.le_succ n)
      have h := H x hx
      rw [filter_new n a ha x b,filter_new n μ hμ x b]
      omega

lemma allow_only_input {n : ℕ} {a μ : Finset ℕ} (ha : a ⊆ ground n) (hμ : μ ⊆ ground n) (j : ℕ) :
    allowed a (insert (n+1) μ) j ↔ 0 < j ∧ allowed a μ (j-1) := by
  constructor
  · intro H
    have last := H _ (mem_insert_self _ _)
    rw [filter_new n μ hμ _ le_rfl,above a ha,above μ hμ] at last
    simp only [card_empty] at last
    refine ⟨by omega,fun x hx => ?_⟩
    have h := H x (mem_insert_of_mem hx)
    rw [filter_new n μ hμ x ((bounded hμ hx).trans (Nat.le_succ n))] at h
    omega
  · rintro ⟨pos,H⟩ x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [filter_new n μ hμ _ le_rfl,above a ha,above μ hμ]
      simp; omega
    · have h := H x hx
      rw [filter_new n μ hμ x ((bounded hμ hx).trans (Nat.le_succ n))]
      omega

lemma bad_succ (n : ℕ) (M : Finset ℕ) (j : ℕ) :
    countBad (n+1) M j = if n+1 ∈ M then
        countBad n M j + (if j = 0 then 2^n else countBad n M (j-1))
      else countBad n M (j+1) + countBad n M j := by
  classical
  have ha : ground n \ M ⊆ ground n := sdiff_subset
  have hn : n+1 ∉ ground n := by simp [ground]
  simp only [countBad,ground_succ,sum_powerset_insert hn]
  by_cases hm : n+1 ∈ M
  · have eq : insert (n+1) (ground n) \ M = ground n \ M := by ext x; simp [mem_sdiff]; grind
    rw [eq,if_pos hm]
    congr 1
    by_cases hj : j=0
    · subst j
      rw [if_pos rfl]
      calc
        _ = ∑ μ ∈ (ground n).powerset, (1 : ℕ) := by
          exact sum_congr rfl fun μ hμ => by simp [rejected,allow_only_input ha (mem_powerset.mp hμ)]
        _ = _ := by simp [ground]
    · rw [if_neg hj]
      exact sum_congr rfl fun μ hμ => by
        simp [rejected,allow_only_input ha (mem_powerset.mp hμ),Nat.pos_of_ne_zero hj]
  · have eq : insert (n+1) (ground n) \ M = insert (n+1) (ground n \ M) := by
      ext x; simp [mem_sdiff]; grind
    rw [eq,if_neg hm]
    congr 1
    · exact sum_congr rfl fun μ hμ => by simp [rejected,allow_absent ha (mem_powerset.mp hμ)]
    · exact sum_congr rfl fun μ hμ => by simp [rejected,allow_both ha (mem_powerset.mp hμ)]

/-- The j-th coefficient, extending the finite list by zeros. -/
def coeff : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j+1 => coeff xs j

def shift : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + coeff xs 0) :: shift xs

lemma coeff_shift (xs : List ℕ) (j : ℕ) :
    coeff (shift xs) j = coeff xs j + coeff xs (j+1) := by
  induction xs generalizing j with
  | nil => simp [shift,coeff]
  | cons x xs ih => cases j <;> simp [shift,coeff,ih]

def profile : ℕ → Finset ℕ → List ℕ
  | 0, _ => []
  | n+1, M =>
    let a := profile n M
    if n+1 ∈ M then (2^n + coeff a 0) :: shift a else shift a

lemma profile_correct (n : ℕ) (M : Finset ℕ) (j : ℕ) :
    coeff (profile n M) j = countBad n M j := by
  induction n generalizing j with
  | zero => simp [profile,coeff,countBad,ground,rejected,allowed]
  | succ n ih =>
    rw [bad_succ]
    by_cases h : n+1 ∈ M
    · cases j <;> simp [profile,h,coeff,coeff_shift,ih,add_comm]
    · simp [profile,h,coeff_shift,ih,add_comm]

def iter : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | n+1, xs => iter n (shift xs)

lemma shift_iter (n : ℕ) (a : List ℕ) : shift (iter n a) = iter n (shift a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (shift a)

lemma profile_above {d : ℕ} (M : Finset ℕ) (hm : M ⊆ ground d) (n : ℕ) :
    profile (d+n) M = iter n (profile d M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : d+n+1 ∉ M := fun e => by have := bounded hm e; omega
    change profile ((d+n)+1) M = iter n (shift (profile d M))
    rw [profile,if_neg h,ih,shift_iter]

def leAll : List ℕ → List ℕ → Bool
  | [], _ => true
  | a::as, [] => (a == 0) && leAll as []
  | a::as, b::bs => decide (a ≤ b) && leAll as bs

lemma leAll_sound {a b : List ℕ} (h : leAll a b = true) (j : ℕ) : coeff a j ≤ coeff b j := by
  induction a generalizing b j with
  | nil => simp [coeff]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [leAll,Bool.and_eq_true,beq_iff_eq] at h
      cases j with
      | zero => simp [coeff,h.1]
      | succ j => exact ih h.2 j
    | cons y ys =>
      simp only [leAll,Bool.and_eq_true,decide_eq_true_eq] at h
      cases j with
      | zero => exact h.1
      | succ j => exact ih h.2 j

lemma iter_mono {a b : List ℕ} (h : ∀ j, coeff a j ≤ coeff b j) (n j : ℕ) :
    coeff (iter n a) j ≤ coeff (iter n b) j := by
  induction n generalizing a b j with
  | zero => exact h j
  | succ n ih =>
    apply ih
    intro j
    simp only [coeff_shift]
    exact Nat.add_le_add (h j) (h (j+1))

/-- Minimum sum of k distinct natural numbers at least a. -/
def floorSum (k a : ℕ) := k*a + k.choose 2

lemma sum_floor (M : Finset ℕ) (a : ℕ) (ha : ∀ x ∈ M, a ≤ x) :
    floorSum M.card a ≤ ∑ x ∈ M, x := by
  induction M using Finset.induction_on_max with
  | empty => simp [floorSum]
  | insert b s hb ih =>
    have hba := ha b (mem_insert_self _ _)
    have hs (x) (hx : x ∈ s) := ha x (mem_insert_of_mem hx)
    have sub : s ⊆ Ico a b := fun x hx => mem_Ico.mpr ⟨hs x hx,hb x hx⟩
    have card := card_le_card sub
    rw [Nat.card_Ico] at card
    have prior := ih hs
    have hn : b ∉ s := fun h => lt_irrefl _ (hb _ h)
    simp only [card_insert_of_notMem hn,sum_insert hn,floorSum,Nat.choose_succ_succ',
      Nat.choose_one_right, Nat.reduceAdd,Nat.add_mul,one_mul] at prior ⊢
    omega

lemma sum_upper (M : Finset ℕ) (n : ℕ) (hn : ∀ x ∈ M, x ≤ n) :
    (∑ x ∈ M, x) + M.card.choose 2 ≤ n*M.card := by
  induction M using Finset.induction_on_max generalizing n with
  | empty => simp
  | insert b s hb ih =>
    have hbn := hn b (mem_insert_self _ _)
    have hlt (x) (hx : x ∈ s) : x ≤ n-1 := by have := hb x hx; omega
    have prior := ih (n-1) hlt
    have hnmem : b ∉ s := fun h => lt_irrefl _ (hb _ h)
    simp only [card_insert_of_notMem hnmem,sum_insert hnmem,Nat.choose_succ_succ',
      Nat.choose_one_right,Nat.reduceAdd,Nat.mul_add,Nat.mul_one]
    by_cases z : n=0
    · have e : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by have := hb x hx; omega)
      simp [e,z] at *; omega
    · have e : n-1+1 = n := by omega
      have m := congrArg (· * s.card) e
      simp only [Nat.add_mul,one_mul] at m
      omega

def possible (n s h : ℕ) := decide (h ≤ n ∧ floorSum h 1 ≤ s ∧ s+h.choose 2 ≤ n*h)

lemma possible_of {M : Finset ℕ} {n} (hM : M ⊆ ground n) :
    possible n (∑ x ∈ M, x) M.card = true := by
  apply decide_eq_true
  refine ⟨?_,sum_floor _ _ (fun x hx => (mem_Icc.mp (hM hx)).1),sum_upper _ _ (fun _ => bounded hM)⟩
  simpa [ground] using card_le_card hM

def box (n s h : ℕ) : Finset ℕ := ((List.range h).map fun i =>
  let k := i+1
  min (n+1-k) ((s-k.choose 2-(h-k+1).choose 2)/k)).toFinset

def boxOK (n s h : ℕ) (B : Finset ℕ) :=
  decide (B ⊆ ground n) && (List.range n).all fun i =>
    let k := (B.filter (i+1 ≤ ·)).card+1
    decide (h < k ∨ n+1-(i+1) < k ∨ s < floorSum k (i+1) + floorSum (h-k) 1)

lemma boxOK_sound {n s h} {M B : Finset ℕ} (hok : boxOK n s h B = true)
    (hM : M ⊆ ground n) (hc : M.card = h) (hs : ∑ x ∈ M, x = s)
    (x : ℕ) (hx : 0 < x) : (M.filter (x ≤ ·)).card ≤ (B.filter (x ≤ ·)).card := by
  by_cases hx' : x ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    simp only [boxOK,Bool.and_eq_true] at hok
    have hi : i ∈ List.range n := List.mem_range.mpr (by omega)
    have test := List.all_eq_true.mp hok.2 i hi
    let k := (B.filter (i+1 ≤ ·)).card+1
    change decide (h < k ∨ n+1-(i+1) < k ∨ s < floorSum k (i+1) + floorSum (h-k) 1) = true at test
    by_contra! failure
    have hk : k ≤ (M.filter (i+1 ≤ ·)).card := failure
    obtain ⟨A,hA,cardA⟩ := exists_subset_card_eq hk
    have sub := hA.trans (filter_subset _ M)
    have small := card_le_card sub
    have interval : A ⊆ Icc (i+1) n := fun y hy =>
      mem_Icc.mpr ⟨(mem_filter.mp (hA hy)).2,bounded hM (sub hy)⟩
    have ncap := card_le_card interval
    rw [Nat.card_Icc] at ncap
    have high := sum_floor A (i+1) (fun y hy => (mem_filter.mp (hA hy)).2)
    have low := sum_floor (M \ A) 1 (fun y hy => (mem_Icc.mp (hM (mem_sdiff.mp hy).1)).1)
    rw [card_sdiff_of_subset sub,cardA,hc] at low
    rw [cardA] at high small ncap
    have tot := sum_sdiff (f := fun x : ℕ => x) sub
    rcases of_decide_eq_true test with t|t|t <;> omega
  · have emp : M.filter (x ≤ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy
      have := bounded hM hy
      omega
    simp [emp]

lemma profile_dominated {d : ℕ} {M U : Finset ℕ} (hm : M ⊆ ground d) (hu : U ⊆ ground d)
    (cmp : ∀ x, 0 < x → (M.filter (x ≤ ·)).card ≤ (U.filter (x ≤ ·)).card) (j : ℕ) :
    coeff (profile d M) j ≤ coeff (profile d U) j := by
  simp only [profile_correct,countBad]
  apply sum_le_sum
  intro μ hμ
  have imp : allowed (ground d \ U) μ j → allowed (ground d \ M) μ j := by
    intro h x hx
    have filt (S : Finset ℕ) (s : S ⊆ ground d) :
        ((ground d \ S).filter (x ≤ ·)).card =
        ((ground d).filter (x ≤ ·)).card - (S.filter (x ≤ ·)).card := by
      have eq : (ground d \ S).filter (x ≤ ·) = ((ground d).filter (x ≤ ·)) \ (S.filter (x ≤ ·)) := by
        ext y
        simp only [mem_filter,mem_sdiff]
        tauto
      rw [eq,card_sdiff_of_subset (filter_subset_filter _ s)]
    have sub := cmp x (mem_Icc.mp ((mem_powerset.mp hμ) hx)).1
    have b := h x hx
    rw [filt U hu] at b
    rw [filt M hm]
    omega
  unfold rejected
  split_ifs <;> first | omega | tauto

def bin (n k : ℕ) := n.descFactorial k / k.factorial

lemma bin_eq (n k : ℕ) : bin n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

def weightSum (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, x::xs => bin n k * x + weightSum n (k+1) xs

lemma weight_next (n k : ℕ) (a : List ℕ) :
    weightSum (n+1) (k+1) a = weightSum n k a + weightSum n (k+1) a := by
  induction a generalizing k with
  | nil => simp [weightSum]
  | cons x xs ih => simp only [weightSum,bin_eq,Nat.choose_succ_succ,add_mul,ih,Nat.succ_eq_add_one]; omega

lemma weight_first (n : ℕ) (a : List ℕ) :
    weightSum (n+1) 0 a = weightSum n 0 a + weightSum n 0 a.tail := by
  cases a with
  | nil => rfl
  | cons x xs => simp [weightSum,bin_eq,weight_next,add_comm,add_left_comm]

lemma weight_initial (a : List ℕ) (k : ℕ) : weightSum 0 (k+1) a = 0 := by
  induction a generalizing k with
  | nil => rfl
  | cons x xs ih => simp [weightSum,bin_eq,ih]

def jump (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => weightSum n 0 (x::xs) :: jump n xs

lemma jump_first (n : ℕ) (a : List ℕ) : coeff (jump n a) 0 = weightSum n 0 a := by
  cases a <;> rfl

lemma jump_zero (a : List ℕ) : jump 0 a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [jump,weightSum,bin_eq,weight_initial,ih]

lemma jump_next (n : ℕ) (a : List ℕ) : shift (jump n a) = jump (n+1) a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [jump,shift,jump_first,ih,weight_first,List.tail_cons]

lemma jump_eq (n : ℕ) (a : List ℕ) : jump n a = iter n a := by
  induction n with
  | zero => exact jump_zero a
  | succ n ih => rw [← jump_next,ih,shift_iter]; rfl

lemma iter_add (s t : ℕ) (a : List ℕ) : iter (s+t) a = iter t (iter s a) := by
  induction s generalizing a with
  | zero => simp [iter]
  | succ s ih => rw [Nat.succ_add]; exact ih (shift a)

lemma growing (a : List ℕ) (n t : ℕ) (hn : n ≤ t) :
    coeff (iter n a) 0 ≤ coeff (iter t a) 0 := by
  have mono : Monotone (fun m => coeff (iter m a) 0) := by
    apply monotone_nat_of_le_succ
    intro m
    change coeff (iter m a) 0 ≤ coeff (iter m (shift a)) 0
    rw [← shift_iter,coeff_shift]
    omega
  exact mono hn

def passes (d T : ℕ) (l : Finset ℕ) (a : List ℕ) :=
  decide (weightSum T 0 a ≤ coeff (profile d {d}) 0) &&
    leAll (jump (T+1) a) (jump (T+1) (profile d l))

lemma passes_sound {d T : ℕ} {l : Finset ℕ} {a} (hc : passes d T l a = true) (t : ℕ) :
    coeff (iter t a) 0 ≤
      max (coeff (iter t (profile d {d})) 0) (coeff (iter t (profile d l)) 0) := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hsmall,hlarge⟩ := hc
  by_cases early : t ≤ T
  · apply le_trans _ (le_max_left _ _)
    rw [← jump_first,jump_eq] at hsmall
    exact (growing _ _ _ early).trans (hsmall.trans (growing _ 0 t (Nat.zero_le _)))
  · apply le_trans _ (le_max_right _ _)
    have h := iter_mono (leAll_sound hlarge) (t-(T+1)) 0
    rw [jump_eq,jump_eq,← iter_add,← iter_add] at h
    simpa only [Nat.add_sub_of_le (show T+1 ≤ t by omega)] using h

/-- Bound an entire class of omissions with specified cardinality and sum by one
rankwise upper shape. A fixed largest part, if present, is kept in P. -/
def group (d T : ℕ) (l P : Finset ℕ) (n s h : ℕ) : Bool :=
  !possible n s h || (boxOK n s h (box n s h) && passes d T l (profile d (P ∪ box n s h)))

lemma group_sound {d T n s h : ℕ} {l P M : Finset ℕ}
    (hg : group d T l P n s h = true) (hn : n ≤ d) (hp : P ⊆ ground d)
    (dis : Disjoint P (ground n)) (hm : M ⊆ ground n) (hc : M.card = h)
    (hs : ∑ x ∈ M, x = s) (t : ℕ) : coeff (iter t (profile d (P ∪ M))) 0 ≤
      max (coeff (iter t (profile d {d})) 0) (coeff (iter t (profile d l)) 0) := by
  have hp' := possible_of hm
  rw [hc,hs] at hp'
  simp only [group,hp',Bool.not_true,Bool.false_or,Bool.and_eq_true] at hg
  obtain ⟨hb,pass⟩ := hg
  have hb' := hb
  simp only [boxOK,Bool.and_eq_true,decide_eq_true_eq] at hb'
  have incl : ground n ⊆ ground d := fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hn⟩
  apply (iter_mono (profile_dominated (union_subset hp (hm.trans incl))
    (union_subset hp (hb'.1.trans incl)) ?_) t 0).trans (passes_sound pass t)
  intro x hx
  have filt (S : Finset ℕ) (sub : S ⊆ ground n) :
      ((P ∪ S).filter (x ≤ ·)).card = (P.filter (x ≤ ·)).card + (S.filter (x ≤ ·)).card := by
    rw [filter_union,card_union_of_disjoint]
    exact (dis.mono_right sub).mono (filter_subset _ _) (filter_subset _ _)
  rw [filt M hm,filt _ hb'.1]
  exact Nat.add_le_add_left (boxOK_sound hb hm hc hs x hx) _

def check (d T : ℕ) (l : Finset ℕ) : Bool := (List.range (d+1)).all fun h =>
  group d T l ∅ d d h || (List.range d).all fun i => group d T l {i+1} i (d-(i+1)) (h-1)

lemma comparison {d T : ℕ} {l M : Finset ℕ} (hd : 0 < d) (hc : check d T l = true)
    (hm : M ⊆ ground d) (hs : ∑ x ∈ M, x = d) (t : ℕ) :
    coeff (iter t (profile d M)) 0 ≤
      max (coeff (iter t (profile d {d})) 0) (coeff (iter t (profile d l)) 0) := by
  have hcM : M.card ≤ d := by simpa [ground] using card_le_card hm
  have row := List.all_eq_true.mp hc M.card (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true] at row
  rcases row with h|h
  · simpa using group_sound h le_rfl (empty_subset _) disjoint_bot_left hm rfl hs t
  · have nonemp : M.Nonempty := by
      by_contra! bad
      simp [bad] at hs
      omega
    let m := M.max' nonemp
    have hmem : m ∈ M := M.max'_mem nonemp
    have bnd := mem_Icc.mp (hm hmem)
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt bnd.1)
    have hiM : i+1 ∈ M := by simpa only [hi] using hmem
    have hlt : i < d := by omega
    have g := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
    have small : M.erase (i+1) ⊆ ground i := by
      intro x hx
      have e := mem_erase.mp hx
      have bound : x ≤ m := M.le_max' x e.2
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hm e.2)).1,by omega⟩
    have dis : Disjoint ({i+1} : Finset ℕ) (ground i) := by simp [ground]
    have sm := sum_erase_add (s := M) (fun x : ℕ => x) hiM
    have hres := group_sound g (Nat.le_of_lt hlt) (singleton_subset_iff.mpr (hm hiM)) dis small
      (card_erase_of_mem hiM) (by omega) t
    simpa only [singleton_union,insert_erase hiM] using hres

lemma uniform {d steps : ℕ} (hd : 0 < d) (l M : Finset ℕ) (hl : l ⊆ ground d)
    (hc : check d steps l = true) (hm : M ⊆ ground d) (hs : ∑ x ∈ M, x = d)
    {N : ℕ} (hn : d ≤ N) :
    countBad N M 0 ≤ max (countBad N {d} 0) (countBad N l 0) := by
  have hr : ({d} : Finset ℕ) ⊆ ground d := singleton_subset_iff.mpr (mem_Icc.mpr ⟨hd,le_rfl⟩)
  have c := comparison hd hc hm hs (N-d)
  rw [← profile_above _ hm,← profile_above _ hr,← profile_above _ hl] at c
  simpa only [Nat.add_sub_of_le hn,profile_correct] using c


noncomputable def goodCount (N : ℕ) (A : Finset ℕ) :=
  {μ : Finset ℕ | μ ⊆ ground N ∧ ∀ x ∈ μ,
    (μ.filter (x ≤ ·)).card ≤ (A.filter (x ≤ ·)).card}.ncard

lemma complement_count (N : ℕ) (M : Finset ℕ) :
    countBad N M 0 + goodCount N (ground N \ M) = 2^N := by
  classical
  let P (μ : Finset ℕ) := allowed (ground N \ M) μ 0
  let s := (ground N).powerset
  have hg : goodCount N (ground N \ M) = (s.filter P).card := by
    unfold goodCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext μ
    simp [s,P,allowed]
  have hb : countBad N M 0 = (s.filter fun μ => ¬P μ).card := by
    unfold countBad rejected
    have flip (μ : Finset ℕ) : (if allowed (ground N \ M) μ 0 then (0 : ℕ) else 1) =
        (if ¬P μ then 1 else 0) := by by_cases h : P μ <;> simp [P] at h ⊢
    simp_rw [flip]
    exact sum_boole _ _
  rw [hb,hg,add_comm,card_filter_add_card_filter_not]
  simp [s,ground]

lemma ground_sum (N : ℕ) : ∑ x ∈ ground N, x = (N+1).choose 2 := by
  have eq : ground N = (range (N+1)).erase 0 := by ext x; simp [ground]; omega
  rw [eq]
  have h := sum_erase_add (range (N+1)) (fun x : ℕ => x) (mem_range.mpr (show 0 < N+1 by omega))
  rw [Nat.add_zero,sum_range_id] at h
  rw [h,Nat.choose_two_right]

def shaped (N : ℕ) (A : Finset ℕ) : Prop :=
  (∃ i ≤ N, A = (ground N).erase i) ∨
  (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧ A = Icc j N ∪ (if k = 0 then ∅ else {k}))

def optimal (N v : ℕ) : Prop :=
  ∃ A : Finset ℕ, (A ⊆ ground N ∧ (∑ x ∈ A, x) = v) ∧ shaped N A ∧
    ∀ μ : Finset ℕ, (μ ⊆ ground N ∧ (∑ x ∈ μ, x) = v) → goodCount N A ≤ goodCount N μ

lemma lift_certificate {N v d steps j k : ℕ} (hd : 0 < d) (hv : v ≤ (N+1).choose 2)
    (hn : d ≤ N) (deficit : (N+1).choose 2-v = d)
    (hj : 0 < j) (hjd : j ≤ d) (hk : k < j) (l : Finset ℕ)
    (form : l = (Icc 1 (j-1)).erase k) (weight : ∑ x ∈ l, x = d)
    (hc : check d steps l = true) : optimal N v := by
  classical
  have top : ground d ⊆ ground N := fun x hx => mem_Icc.mpr
    ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans hn⟩
  have hl : l ⊆ ground d := by
    rw [form]
    intro x hx
    obtain ⟨hpos,hlt⟩ := mem_Icc.mp (mem_of_mem_erase hx)
    exact mem_Icc.mpr ⟨hpos,by omega⟩
  have hr : ({d} : Finset ℕ) ⊆ ground d := singleton_subset_iff.mpr (mem_Icc.mpr ⟨hd,le_rfl⟩)
  let R : Finset ℕ := {d}
  let M := if countBad N R 0 ≤ countBad N l 0 then l else R
  have casesM : M = l ∨ M = R := by dsimp [M]; split <;> simp
  have hM : M ⊆ ground N := by rcases casesM with eq|eq <;> rw [eq]; exacts [hl.trans top,hr.trans top]
  have hsum : ∑ x ∈ M, x = d := by rcases casesM with eq|eq <;> simp [eq,R,weight]
  have hbad : countBad N M 0 = max (countBad N R 0) (countBad N l 0) := by
    dsimp [M]
    split <;> rename_i h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]
  refine ⟨ground N \ M,⟨sdiff_subset,?_⟩,?_,?_⟩
  · have s := sum_sdiff (f := fun x : ℕ => x) hM
    change (∑ x ∈ ground N \ M, x) + (∑ x ∈ M, x) = ∑ x ∈ ground N, x at s
    rw [ground_sum,hsum] at s
    omega
  · rcases casesM with eq|eq
    · right
      refine ⟨j,k,hj,hjd.trans hn,hk,?_⟩
      rw [eq,form]
      ext x
      by_cases h : k=0 <;> simp [ground,h,mem_sdiff] <;> omega
    · left
      exact ⟨d,hn,by rw [eq]; ext x; simp [R,mem_sdiff,and_comm]⟩
  · rintro μ ⟨hμ,sumμ⟩
    let B := ground N \ μ
    have bs : ∑ x ∈ B, x = d := by
      have s := sum_sdiff (f := fun x : ℕ => x) hμ
      change (∑ x ∈ B, x) + (∑ x ∈ μ, x) = ∑ x ∈ ground N, x at s
      rw [ground_sum,sumμ] at s
      omega
    have bd : B ⊆ ground d := by
      intro x hx
      have lo := (mem_Icc.mp (mem_sdiff.mp hx).1).1
      have le := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hx
      exact mem_Icc.mpr ⟨lo,le.trans_eq bs⟩
    have compare := uniform hd l B hl hc bd bs hn
    rw [← hbad] at compare
    have c1 := complement_count N M
    have c2 := complement_count N B
    have recover : ground N \ B = μ := by
      ext x
      simp only [B,mem_sdiff]
      constructor
      · rintro ⟨hx,hnx⟩
        by_contra h
        exact hnx ⟨hx,h⟩
      · intro hx
        exact ⟨hμ hx,fun v => v.2 hx⟩
    rw [recover] at c2
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked26 : check 26 57 ({1,3,4,5,6,7} : Finset ℕ) = true := by decide +kernel

private theorem deficit26 {N v : ℕ} (hn : 26 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 26) : optimal N v :=
  lift_certificate (d := 26) (steps := 57) (j := 8) (k := 2)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,3,4,5,6,7}
    (by decide) (by decide) checked26

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked27 : check 27 58 ({2,3,4,5,6,7} : Finset ℕ) = true := by decide +kernel

private theorem deficit27 {N v : ℕ} (hn : 27 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 27) : optimal N v :=
  lift_certificate (d := 27) (steps := 58) (j := 8) (k := 1)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {2,3,4,5,6,7}
    (by decide) (by decide) checked27

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked28 : check 28 41 ({1,2,3,4,5,6,7} : Finset ℕ) = true := by decide +kernel

private theorem deficit28 {N v : ℕ} (hn : 28 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 28) : optimal N v :=
  lift_certificate (d := 28) (steps := 41) (j := 8) (k := 0)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7}
    (by decide) (by decide) checked28

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked29 : check 29 48 ({1,2,3,4,5,6,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit29 {N v : ℕ} (hn : 29 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 29) : optimal N v :=
  lift_certificate (d := 29) (steps := 48) (j := 9) (k := 7)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,8}
    (by decide) (by decide) checked29

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked30 : check 30 56 ({1,2,3,4,5,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit30 {N v : ℕ} (hn : 30 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 30) : optimal N v :=
  lift_certificate (d := 30) (steps := 56) (j := 9) (k := 6)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,7,8}
    (by decide) (by decide) checked30

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked31 : check 31 66 ({1,2,3,4,6,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit31 {N v : ℕ} (hn : 31 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 31) : optimal N v :=
  lift_certificate (d := 31) (steps := 66) (j := 9) (k := 5)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,6,7,8}
    (by decide) (by decide) checked31

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked32 : check 32 76 ({1,2,3,5,6,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit32 {N v : ℕ} (hn : 32 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 32) : optimal N v :=
  lift_certificate (d := 32) (steps := 76) (j := 9) (k := 4)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,5,6,7,8}
    (by decide) (by decide) checked32

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked33 : check 33 89 ({1,2,4,5,6,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit33 {N v : ℕ} (hn : 33 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 33) : optimal N v :=
  lift_certificate (d := 33) (steps := 89) (j := 9) (k := 3)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,4,5,6,7,8}
    (by decide) (by decide) checked33

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked34 : check 34 102 ({1,3,4,5,6,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit34 {N v : ℕ} (hn : 34 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 34) : optimal N v :=
  lift_certificate (d := 34) (steps := 102) (j := 9) (k := 2)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,3,4,5,6,7,8}
    (by decide) (by decide) checked34

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked35 : check 35 102 ({2,3,4,5,6,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit35 {N v : ℕ} (hn : 35 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 35) : optimal N v :=
  lift_certificate (d := 35) (steps := 102) (j := 9) (k := 1)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {2,3,4,5,6,7,8}
    (by decide) (by decide) checked35

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked36 : check 36 74 ({1,2,3,4,5,6,7,8} : Finset ℕ) = true := by decide +kernel

private theorem deficit36 {N v : ℕ} (hn : 36 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 36) : optimal N v :=
  lift_certificate (d := 36) (steps := 74) (j := 9) (k := 0)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,8}
    (by decide) (by decide) checked36

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked37 : check 37 84 ({1,2,3,4,5,6,7,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit37 {N v : ℕ} (hn : 37 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 37) : optimal N v :=
  lift_certificate (d := 37) (steps := 84) (j := 10) (k := 8)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,9}
    (by decide) (by decide) checked37

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked38 : check 38 95 ({1,2,3,4,5,6,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit38 {N v : ℕ} (hn : 38 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 38) : optimal N v :=
  lift_certificate (d := 38) (steps := 95) (j := 10) (k := 7)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,8,9}
    (by decide) (by decide) checked38

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked39 : check 39 108 ({1,2,3,4,5,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit39 {N v : ℕ} (hn : 39 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 39) : optimal N v :=
  lift_certificate (d := 39) (steps := 108) (j := 10) (k := 6)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,7,8,9}
    (by decide) (by decide) checked39

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked40 : check 40 122 ({1,2,3,4,6,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit40 {N v : ℕ} (hn : 40 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 40) : optimal N v :=
  lift_certificate (d := 40) (steps := 122) (j := 10) (k := 5)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,6,7,8,9}
    (by decide) (by decide) checked40

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked41 : check 41 138 ({1,2,3,5,6,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit41 {N v : ℕ} (hn : 41 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 41) : optimal N v :=
  lift_certificate (d := 41) (steps := 138) (j := 10) (k := 4)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,5,6,7,8,9}
    (by decide) (by decide) checked41

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked42 : check 42 155 ({1,2,4,5,6,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit42 {N v : ℕ} (hn : 42 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 42) : optimal N v :=
  lift_certificate (d := 42) (steps := 155) (j := 10) (k := 3)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,4,5,6,7,8,9}
    (by decide) (by decide) checked42

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked43 : check 43 174 ({1,3,4,5,6,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit43 {N v : ℕ} (hn : 43 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 43) : optimal N v :=
  lift_certificate (d := 43) (steps := 174) (j := 10) (k := 2)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,3,4,5,6,7,8,9}
    (by decide) (by decide) checked43

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked44 : check 44 175 ({2,3,4,5,6,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit44 {N v : ℕ} (hn : 44 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 44) : optimal N v :=
  lift_certificate (d := 44) (steps := 175) (j := 10) (k := 1)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {2,3,4,5,6,7,8,9}
    (by decide) (by decide) checked44

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked45 : check 45 127 ({1,2,3,4,5,6,7,8,9} : Finset ℕ) = true := by decide +kernel

private theorem deficit45 {N v : ℕ} (hn : 45 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 45) : optimal N v :=
  lift_certificate (d := 45) (steps := 127) (j := 10) (k := 0)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,8,9}
    (by decide) (by decide) checked45

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked46 : check 46 142 ({1,2,3,4,5,6,7,8,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit46 {N v : ℕ} (hn : 46 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 46) : optimal N v :=
  lift_certificate (d := 46) (steps := 142) (j := 11) (k := 9)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,8,10}
    (by decide) (by decide) checked46

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked47 : check 47 158 ({1,2,3,4,5,6,7,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit47 {N v : ℕ} (hn : 47 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 47) : optimal N v :=
  lift_certificate (d := 47) (steps := 158) (j := 11) (k := 8)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,9,10}
    (by decide) (by decide) checked47

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked48 : check 48 175 ({1,2,3,4,5,6,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit48 {N v : ℕ} (hn : 48 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 48) : optimal N v :=
  lift_certificate (d := 48) (steps := 175) (j := 11) (k := 7)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,8,9,10}
    (by decide) (by decide) checked48

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked49 : check 49 194 ({1,2,3,4,5,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit49 {N v : ℕ} (hn : 49 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 49) : optimal N v :=
  lift_certificate (d := 49) (steps := 194) (j := 11) (k := 6)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,7,8,9,10}
    (by decide) (by decide) checked49

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked50 : check 50 215 ({1,2,3,4,6,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit50 {N v : ℕ} (hn : 50 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 50) : optimal N v :=
  lift_certificate (d := 50) (steps := 215) (j := 11) (k := 5)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,6,7,8,9,10}
    (by decide) (by decide) checked50

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked51 : check 51 237 ({1,2,3,5,6,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit51 {N v : ℕ} (hn : 51 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 51) : optimal N v :=
  lift_certificate (d := 51) (steps := 237) (j := 11) (k := 4)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,5,6,7,8,9,10}
    (by decide) (by decide) checked51

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked52 : check 52 262 ({1,2,4,5,6,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit52 {N v : ℕ} (hn : 52 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 52) : optimal N v :=
  lift_certificate (d := 52) (steps := 262) (j := 11) (k := 3)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,4,5,6,7,8,9,10}
    (by decide) (by decide) checked52

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked53 : check 53 289 ({1,3,4,5,6,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit53 {N v : ℕ} (hn : 53 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 53) : optimal N v :=
  lift_certificate (d := 53) (steps := 289) (j := 11) (k := 2)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,3,4,5,6,7,8,9,10}
    (by decide) (by decide) checked53

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked54 : check 54 290 ({2,3,4,5,6,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit54 {N v : ℕ} (hn : 54 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 54) : optimal N v :=
  lift_certificate (d := 54) (steps := 290) (j := 11) (k := 1)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {2,3,4,5,6,7,8,9,10}
    (by decide) (by decide) checked54

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked55 : check 55 213 ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) = true := by decide +kernel

private theorem deficit55 {N v : ℕ} (hn : 55 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 55) : optimal N v :=
  lift_certificate (d := 55) (steps := 213) (j := 11) (k := 0)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,8,9,10}
    (by decide) (by decide) checked55

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked56 : check 56 233 ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit56 {N v : ℕ} (hn : 56 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 56) : optimal N v :=
  lift_certificate (d := 56) (steps := 233) (j := 12) (k := 10)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,8,9,11}
    (by decide) (by decide) checked56

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked57 : check 57 255 ({1,2,3,4,5,6,7,8,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit57 {N v : ℕ} (hn : 57 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 57) : optimal N v :=
  lift_certificate (d := 57) (steps := 255) (j := 12) (k := 9)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,8,10,11}
    (by decide) (by decide) checked57

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked58 : check 58 279 ({1,2,3,4,5,6,7,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit58 {N v : ℕ} (hn : 58 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 58) : optimal N v :=
  lift_certificate (d := 58) (steps := 279) (j := 12) (k := 8)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,7,9,10,11}
    (by decide) (by decide) checked58

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked59 : check 59 305 ({1,2,3,4,5,6,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit59 {N v : ℕ} (hn : 59 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 59) : optimal N v :=
  lift_certificate (d := 59) (steps := 305) (j := 12) (k := 7)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,6,8,9,10,11}
    (by decide) (by decide) checked59

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked60 : check 60 333 ({1,2,3,4,5,7,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit60 {N v : ℕ} (hn : 60 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 60) : optimal N v :=
  lift_certificate (d := 60) (steps := 333) (j := 12) (k := 6)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,5,7,8,9,10,11}
    (by decide) (by decide) checked60

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked61 : check 61 363 ({1,2,3,4,6,7,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit61 {N v : ℕ} (hn : 61 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 61) : optimal N v :=
  lift_certificate (d := 61) (steps := 363) (j := 12) (k := 5)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,4,6,7,8,9,10,11}
    (by decide) (by decide) checked61

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked62 : check 62 396 ({1,2,3,5,6,7,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit62 {N v : ℕ} (hn : 62 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 62) : optimal N v :=
  lift_certificate (d := 62) (steps := 396) (j := 12) (k := 4)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,3,5,6,7,8,9,10,11}
    (by decide) (by decide) checked62

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked63 : check 63 431 ({1,2,4,5,6,7,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit63 {N v : ℕ} (hn : 63 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 63) : optimal N v :=
  lift_certificate (d := 63) (steps := 431) (j := 12) (k := 3)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,2,4,5,6,7,8,9,10,11}
    (by decide) (by decide) checked63

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked64 : check 64 468 ({1,3,4,5,6,7,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit64 {N v : ℕ} (hn : 64 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 64) : optimal N v :=
  lift_certificate (d := 64) (steps := 468) (j := 12) (k := 2)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {1,3,4,5,6,7,8,9,10,11}
    (by decide) (by decide) checked64

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
private theorem checked65 : check 65 469 ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) = true := by decide +kernel

private theorem deficit65 {N v : ℕ} (hn : 65 ≤ N) (hv : v ≤ (N+1).choose 2)
    (hd : (N+1).choose 2 - v = 65) : optimal N v :=
  lift_certificate (d := 65) (steps := 469) (j := 12) (k := 1)
    (by decide) hv hn hd (by decide) (by decide) (by decide) {2,3,4,5,6,7,8,9,10,11}
    (by decide) (by decide) checked65

theorem small_deficit_range {N v d : ℕ} (hd : 26 ≤ d) (hu : d ≤ 65)
    (hn : d ≤ N) (hv : v ≤ (N+1).choose 2) (eq : (N+1).choose 2-v = d) : optimal N v := by
  interval_cases d
  · exact deficit26 hn hv eq
  · exact deficit27 hn hv eq
  · exact deficit28 hn hv eq
  · exact deficit29 hn hv eq
  · exact deficit30 hn hv eq
  · exact deficit31 hn hv eq
  · exact deficit32 hn hv eq
  · exact deficit33 hn hv eq
  · exact deficit34 hn hv eq
  · exact deficit35 hn hv eq
  · exact deficit36 hn hv eq
  · exact deficit37 hn hv eq
  · exact deficit38 hn hv eq
  · exact deficit39 hn hv eq
  · exact deficit40 hn hv eq
  · exact deficit41 hn hv eq
  · exact deficit42 hn hv eq
  · exact deficit43 hn hv eq
  · exact deficit44 hn hv eq
  · exact deficit45 hn hv eq
  · exact deficit46 hn hv eq
  · exact deficit47 hn hv eq
  · exact deficit48 hn hv eq
  · exact deficit49 hn hv eq
  · exact deficit50 hn hv eq
  · exact deficit51 hn hv eq
  · exact deficit52 hn hv eq
  · exact deficit53 hn hv eq
  · exact deficit54 hn hv eq
  · exact deficit55 hn hv eq
  · exact deficit56 hn hv eq
  · exact deficit57 hn hv eq
  · exact deficit58 hn hv eq
  · exact deficit59 hn hv eq
  · exact deficit60 hn hv eq
  · exact deficit61 hn hv eq
  · exact deficit62 hn hv eq
  · exact deficit63 hn hv eq
  · exact deficit64 hn hv eq
  · exact deficit65 hn hv eq

end PartitionDeficit

theorem OMA.solution : OMA.R_arxiv_1911_11038_R1_H2_R1.H1 := by
  intro N v d hd hu hn hv eq
  exact PartitionDeficit.small_deficit_range hd hu hn hv eq
