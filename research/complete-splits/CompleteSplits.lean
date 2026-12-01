import Mathlib

open Finset

namespace CompleteSplits

def weight (w : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, w j

def load {k : ℕ} (w : ℕ → ℕ) (n : ℕ) (c : ℕ → Fin k) (b : Fin k) :=
  ∑ j ∈ range n, if c j=b then w j else 0

/-- Every vector with the correct total is attainable using each item once. -/
def complete (w : ℕ → ℕ) (n k : ℕ) :=
  ∀ g : Fin k → ℕ, ∑ i,g i = weight w n → ∃ c : ℕ → Fin k, ∀ b, load w n c b = g b

/-- A constructive greedy criterion. Sorting is unnecessary in this direction. -/
theorem sufficient {w : ℕ → ℕ} {k n : ℕ}
    (bound : ∀ i<n, k*(w i-1) ≤ weight w i) : complete w n (k+1) := by
  induction n with
  | zero =>
    intro g total
    refine ⟨fun _ => 0, fun b => ?_⟩
    have le := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ b)
    have total0 : ∑ i,g i = 0 := by simpa only [weight,range_zero,sum_empty] using total
    simpa [load] using (show 0=g b by omega)
  | succ n ih =>
    intro g total
    have sum : ∑ j,g j = weight w n+w n := by simpa [weight,sum_range_succ] using total
    have big : ∃ b, w n ≤ g b := by
      by_contra! little
      have pos : 0<w n := lt_of_le_of_lt (Nat.zero_le _) (little 0)
      have ub := sum_le_sum (s:=univ) (g:=fun _ : Fin (k+1) => w n-1)
        (fun j _ => show g j≤w n-1 by have := little j;omega)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
      change ∑ j,g j ≤ (k+1)*(w n-1) at ub
      rw [Nat.add_mul,one_mul] at ub
      have := bound n (by omega)
      omega
    obtain ⟨b,fit⟩ := big
    let g' := Function.update g b (g b-w n)
    have point (j : Fin (k+1)) : g' j + (if j=b then w n else 0) = g j := by
      by_cases h : j=b <;> simp [g',h,Nat.sub_add_cancel fit]
    have smaller : ∑ j,g' j=weight w n := by
      have E := congrArg (fun f : Fin (k+1) → ℕ => ∑ j,f j) (funext point)
      change (∑ j, (g' j + if j=b then w n else 0)) = _ at E
      simp [sum_add_distrib] at E
      omega
    obtain ⟨c,hc⟩ := ih (fun i hi => bound i (by omega)) g' smaller
    refine ⟨Function.update c n b,fun j => ?_⟩
    unfold load
    rw [sum_range_succ]
    have old : (∑ x ∈ range n, if Function.update c n b x=j then w x else 0) = load w n c j :=
      sum_congr rfl (fun x hx => by rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hx))])
    rw [old,hc,Function.update_self]
    simpa only [eq_comm] using point j

/-- Every attainable total up to k*t fits in k bins of capacity t. -/
private theorem fill (k t s : ℕ) (h : s≤k*t) :
    ∃ g : Fin k → ℕ, (∀ i,g i≤t) ∧ ∑ i,g i=s := by
  induction k generalizing s with
  | zero =>
    exact ⟨Fin.elim0,(fun i => i.elim0),by simp_all⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨g,hg,sum⟩ := ih (s-min s t) (by omega)
    refine ⟨Fin.cons (min s t) g,Fin.forall_fin_succ.mpr ⟨min_le_right ..,hg⟩,?_⟩
    simp [Fin.sum_univ_succ,sum]

/-- For sorted weights the greedy criterion is also necessary. -/
theorem necessary {w : ℕ → ℕ} {k n : ℕ}
    (sorted : ∀ i j, i≤j → j < n → w i≤w j) (all : complete w n (k+1)) :
    ∀ i<n, k*(w i-1) ≤ weight w i := by
  intro i hi
  by_contra! fail
  have wp : 0<w i := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at fail
  obtain ⟨g,hg,sum⟩ := fill k (w i-1) (weight w i+1) (by omega)
  have mono : Monotone (weight w) := monotone_nat_of_le_succ (fun t => by simp [weight,sum_range_succ])
  have inc : weight w i+w i ≤ weight w n := by simpa [weight,sum_range_succ] using mono (show i+1≤n by omega)
  let goals : Fin (k+1) → ℕ := Fin.cons (weight w n-(weight w i+1)) g
  have total : ∑ j,goals j = weight w n := by simp [goals,Fin.sum_univ_succ,sum];omega
  obtain ⟨c,hc⟩ := all goals total
  have early {j : ℕ} {b : Fin k} (jn : j < n) (jb : c j=b.succ) : j < i := by
    by_contra! ge
    have le := single_le_sum (f:=fun x => if c x=b.succ then w x else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr jn)
    change (if c j=b.succ then w j else 0) ≤ load w n c b.succ at le
    simp [jb,hc,goals] at le
    have := hg b
    have := sorted i j ge jn
    omega
  have small (j : ℕ) : (∑ b : Fin k, if c j=b.succ then w j else 0) ≤ w j := by
    by_cases h : ∃ b : Fin k, c j=b.succ
    · obtain ⟨b,hb⟩ := h
      simp [hb,Fin.succ_inj]
    · push Not at h; simp [h]
  have per (j : ℕ) (hj : j∈range n) :
      (∑ b : Fin k, if c j=b.succ then w j else 0) ≤ (if j < i then w j else 0) := by
    by_cases h : j < i
    · simpa [h] using small j
    · have none (b : Fin k) : c j ≠ b.succ := fun eq => h (early (mem_range.mp hj) eq)
      simp [h,none]
  have bound := sum_le_sum per
  rw [← sum_comm] at bound
  change (∑ b : Fin k,load w n c b.succ) ≤ _ at bound
  simp only [hc,goals,Fin.cons_succ,sum] at bound
  have same : (∑ j ∈ range n, if j < i then w j else 0) = weight w i := by
    rw [← sum_filter]
    congr 1
    ext j;simp;omega
  omega

theorem criterion {w : ℕ → ℕ} {k n : ℕ}
    (sorted : ∀ i j, i≤j → j < n → w i≤w j) :
    complete w n (k+1) ↔ ∀ i<n, k*(w i-1) ≤ weight w i :=
  ⟨necessary sorted,sufficient⟩

def balanced (w : ℕ → ℕ) (n : ℕ) := ∃ J ⊆ range n, ∑ j ∈ J,w j = ∑ j ∈ range n \ J,w j

/-- Two arbitrary final items are allowed. If the prefix covers all subset
sums, parity and the largest-item bound are together necessary and sufficient. -/
theorem two_large {n : ℕ} {w : ℕ → ℕ}
    (prefixBound : ∀ i<n, w i ≤ 1+weight w i) (ab : w n ≤ w (n+1)) :
    balanced w (n+2) ↔ Even (weight w (n+2)) ∧ w (n+1) ≤ weight w n+w n := by
  let S := weight w n
  let a := w n
  let b := w (n+1)
  have total : weight w (n+2)=S+a+b := by simp [weight,S,a,b,sum_range_succ]
  constructor
  · rintro ⟨J,hJ,e⟩
    have all := sum_sdiff hJ (f:=w)
    change _ + _ = weight w (n+2) at all
    have large : b ≤ ∑ j ∈ J,w j := by
      by_cases mem : n+1∈J
      · exact single_le_sum (fun i _ => Nat.zero_le (w i)) mem
      · rw [e]
        exact single_le_sum (fun i _ => Nat.zero_le (w i)) (mem_sdiff.mpr ⟨mem_range.mpr (by omega),mem⟩)
    exact ⟨⟨_,all.symm.trans (by rw [←e])⟩,by change b≤S+a;omega⟩
  · rintro ⟨⟨t,ht⟩,tri⟩
    change b≤S+a at tri
    change a≤b at ab
    have comp := sufficient (w:=w) (n:=n) (k:=1) (fun i hi => by
      have := prefixBound i hi
      simp only [one_mul];omega)
    let g : Fin 2 → ℕ := ![t-a,t-b]
    have sum : ∑ j,g j = S := by simp [g,Fin.sum_univ_two];omega
    obtain ⟨c,hc⟩ := comp g sum
    let A := (range n).filter (fun j => c j=0)
    have subset : A ⊆ range n := filter_subset ..
    have part : ∑ j ∈ A,w j = t-a := by
      simpa [A,load,g,sum_filter] using hc 0
    let J := insert n A
    have fresh : n∉A := fun h => Nat.lt_irrefl _ (mem_range.mp (subset h))
    have js : J ⊆ range (n+2) := insert_subset (by simp) (subset.trans (range_mono (by omega)))
    have half : ∑ j ∈ J,w j = t := by dsimp [J];rw [sum_insert fresh,part];change a+(t-a)=t;omega
    have all := sum_sdiff js (f:=w)
    change _ + _ = weight w (n+2) at all
    exact ⟨J,js,by omega⟩

/-- Place r additional unit weights before the original list. -/
def pad (r : ℕ) (w : ℕ → ℕ) (i : ℕ) := if i<r then 1 else w (i-r)

private theorem weight_pad (r : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    weight (pad r w) (r+i)=r+weight w i := by
  induction i with
  | zero =>
    have all : (∑ j ∈ range r,pad r w j) = ∑ _j ∈ range r,(1:ℕ) :=
      sum_congr rfl (fun j hj => if_pos (mem_range.mp hj))
    simpa [weight] using all
  | succ i ih =>
    change weight (pad r w) ((r+i)+1)=r+weight w (i+1)
    simp only [weight,sum_range_succ] at ih ⊢
    rw [ih]
    simp [pad,Nat.add_assoc]

/-- Exact unit padding needed to realize every (k+1)-way split. -/
theorem padding_criterion {n k r : ℕ} {w : ℕ → ℕ} (positive : ∀ i<n, 0<w i)
    (sorted : ∀ i j, i≤j → j<n → w i≤w j) :
    complete (pad r w) (r+n) (k+1) ↔
      (range n).sup (fun i => k*(w i-1)-weight w i) ≤ r := by
  have order : ∀ i j, i≤j → j<r+n → pad r w i≤pad r w j := by
    intro i j ij jn
    unfold pad
    split_ifs with a b b
    · exact le_rfl
    · exact positive _ (by omega)
    · omega
    · exact sorted _ _ (by omega) (by omega)
  rw [criterion order,Finset.sup_le_iff]
  constructor
  · intro h i hi
    have E := h (r+i) (by have := mem_range.mp hi;omega)
    rw [weight_pad] at E
    simp [pad] at E
    omega
  · intro h i hi
    by_cases lt : i<r
    · simp [pad,lt]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ i by omega)
      have E := h j (mem_range.mpr (by omega))
      rw [weight_pad]
      simp [pad];omega

#print axioms criterion
#print axioms two_large
#print axioms padding_criterion
end CompleteSplits
