import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-! A finite geometric-series sieve for primes with smooth successors. -/
open Finset

private abbrev Triple := ℕ × ℕ × ℕ
private def value (t : Triple) : ℕ := 2^(t.1+1)*17^t.2.1*29^t.2.2
private def weight (t : Triple) : ℚ := (1/2:ℚ)^t.1 * ((1/17:ℚ)^t.2.1 * (1/29:ℚ)^t.2.2)
private def sieveBox : Finset Triple := range 10 ×ˢ (range 3 ×ˢ range 3)
private def inside (t : Triple) : ℚ :=
  let p := value t - 1
  if p > 7 ∧ p % 3 = 1 ∧ (p > 1000 ∨ p.Prime) then (1:ℚ)/(p-1:ℚ) else 0

private theorem box_bound :
    (∑ t ∈ sieveBox, inside t) + (2:ℚ)*(17/16)*(29/28) - ∑ t ∈ sieveBox, weight t ≤ 1/14 := by
  decide +kernel

private theorem geom {r : ℚ} (hr : 0 ≤ r) (hl : r < 1) (N : ℕ) :
    ∑ k ∈ range N, r^k ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr N]

private theorem total_weight (Z : Finset Triple) : ∑ t ∈ Z, weight t ≤ (2:ℚ)*(17/16)*(29/28) := by
  let N := Z.sup (fun t ↦ t.1+t.2.1+t.2.2) + 1
  let D := range N
  have sub : Z ⊆ D ×ˢ (D ×ˢ D) := by
    intro t ht
    have m := Finset.le_sup (f := fun t : Triple ↦ t.1+t.2.1+t.2.2) ht
    simp only [D,N,Finset.mem_product,Finset.mem_range]
    omega
  calc
    _ ≤ ∑ t ∈ D ×ˢ (D ×ˢ D), weight t :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun t _ _ ↦ by dsimp [weight]; positivity
    _ = (∑ i ∈ D,(1/2:ℚ)^i)*((∑ j ∈ D,(1/17:ℚ)^j)*(∑ k ∈ D,(1/29:ℚ)^k)) := by
      simp only [Finset.sum_product, weight]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
      have h2 := geom (r:=1/2) (by norm_num) (by norm_num) N
      have h17 := geom (r:=1/17) (by norm_num) (by norm_num) N
      have h29 := geom (r:=1/29) (by norm_num) (by norm_num) N
      norm_num at h2 h17 h29
      rw [mul_assoc]
      gcongr

private theorem coordinates {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (supp : (p+1).primeFactors ⊆ {2,17,29}) : ∃ t, value t = p+1 := by
  have factor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self (n:=p+1) (by omega)
  let e := (p+1).factorization
  have even : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
  have h2 : 1 ≤ e 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp (by simpa using even)
  refine ⟨(e 2-1,e 17,e 29), ?_⟩
  have eq : ∏ q ∈ ({2,17,29}:Finset ℕ), q ^ e q = p+1 := by
    rw [← factor]
    symm
    apply Finset.prod_subset supp
    intro q _ no
    have hz : e q = 0 := by
      by_contra nonzero
      apply no
      rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
    rw [hz,pow_zero]
  dsimp [value]
  rw [Nat.sub_add_cancel h2]
  simpa [mul_assoc] using eq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro S admissible
  classical
  let c (p : ℕ) := if hp : p ∈ S then (coordinates (admissible p hp).1
    (admissible p hp).2.1 (admissible p hp).2.2.2).choose else ((0,0,0) : Triple)
  have spec p (hp : p ∈ S) : value (c p) = p+1 := by
    simpa only [c,dif_pos hp] using (coordinates (admissible p hp).1
      (admissible p hp).2.1 (admissible p hp).2.2.2).choose_spec
  have inj : Set.InjOn c S := by
    intro p hp q hq h
    have e := congrArg value h
    rw [spec p hp, spec q hq] at e
    omega
  let A := S.image c
  let Z := A ∪ sieveBox
  let cost (t : Triple) := if t ∈ sieveBox then inside t else weight t
  have compare p (hp : p ∈ S) : (1:ℚ)/(p-1:ℚ) ≤ cost (c p) := by
    obtain ⟨pr,gt,m,_⟩ := admissible p hp
    dsimp only [cost]
    split_ifs
    · simp [inside,spec p hp,gt,m,pr]
    · have eq : weight (c p) = (2:ℚ)/(value (c p):ℚ) := by
        simp only [value,weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,pow_succ]
        field_simp
      rw [eq,spec p hp,Nat.cast_add_one]
      have gp : (7:ℚ)<p := by exact_mod_cast gt
      have h1 : (0:ℚ)<p-1 := by linarith
      have h2 : (0:ℚ)<p+1 := by linarith
      field_simp [h1,h2]
      linarith
  have pos (t : Triple) : 0 ≤ cost t := by
    dsimp [cost]
    split_ifs
    · unfold inside
      dsimp only
      split_ifs with ok
      · have gp : (7:ℚ) < ↑(value t-1) := by exact_mod_cast ok.1
        exact div_nonneg zero_le_one (by linarith)
      · rfl
    · dsimp [weight]; positivity
  have csum : ∑ p ∈ S,(1:ℚ)/(p-1:ℚ) ≤ ∑ t ∈ Z,cost t := by
    calc
      _ ≤ ∑ p ∈ S,cost (c p) := Finset.sum_le_sum compare
      _ = ∑ t ∈ A,cost t := (Finset.sum_image inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun t _ _ ↦ pos t
  have sub : sieveBox ⊆ Z := Finset.subset_union_right
  have part := Finset.sum_sdiff (f:=cost) sub
  have partW := Finset.sum_sdiff (f:=weight) sub
  have head : ∑ t ∈ sieveBox,cost t = ∑ t ∈ sieveBox,inside t :=
    Finset.sum_congr rfl fun t ht ↦ by simp [cost,ht]
  have tail : ∑ t ∈ Z \ sieveBox,cost t = ∑ t ∈ Z \ sieveBox,weight t :=
    Finset.sum_congr rfl fun t ht ↦ by simp [cost,(Finset.mem_sdiff.mp ht).2]
  rw [head,tail] at part
  linarith only [csum,part,partW,total_weight Z,box_bound]
