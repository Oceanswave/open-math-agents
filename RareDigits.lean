import FrequentExpansion
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820

noncomputable def indexAt (y : ℝ) (n : ℕ) : ℕ := ⌊(2:ℝ)^n*y⌋₊
noncomputable def wordFrequency (y : ℝ) (n i : ℕ) : ℕ :=
  (digits (n/6) (indexAt y n/2^(n%6))).count i

private theorem local_area {n j : ℕ} {y : ℝ} (nonneg : 0≤y) (ltOne : y<1)
    (jb : j<2^n) (near : |(j:ℝ)-2^n*y|≤3) (cheap : area n j≤2^n) :
    area n (indexAt y n)≤(n+1)^8*2^n := by
  let i:=indexAt y n
  have zpos : 0≤(2:ℝ)^n*y := mul_nonneg (by positivity) nonneg
  have bot : (i:ℝ)≤2^n*y := Nat.floor_le zpos
  have top : (2:ℝ)^n*y < i+1 := Nat.lt_floor_add_one _
  have ib : i<2^n := by
    apply (Nat.floor_lt zpos).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left ltOne (show (0:ℝ)<2^n by positivity)
  obtain ⟨left,right⟩:=abs_le.mp near
  have ij : i≤j+4 := by exact_mod_cast (show (i:ℝ)≤j+4 by linarith)
  have ji : j ≤ i+4 := by exact_mod_cast (show (j:ℝ) ≤ i+4 by linarith)
  have a:=close_four ib.le jb.le ij ji
  have b:=close_four (n:=n) (i:=i+1) (j:=j+1) (by omega) (by omega) (by omega) (by omega)
  calc
    area n (indexAt y n) ≤ (n+1)^4*den n j*((n+1)^4*den n (j+1)) := Nat.mul_le_mul a b
    _ = (n+1)^8*area n j := by unfold area;ring
    _ ≤ _ := Nat.mul_le_mul_left _ cheap

/-- Two distinct crossings force a fixed six-bit word to be underrepresented infinitely often
in the binary expansion of the ordinate of one crossing. The blocks are aligned at its first digit. -/
theorem recurring_rare_word {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ∃ i : Fin 64,∀ base : ℕ,
      ∃ n>base,wordFrequency (curve z) n i<n/396 := by
  classical
  obtain ⟨z,hz,eq,wide⟩:=recurring_wide hf hx hy xy cx cy
  have yp : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have ylt : curve z<1 := by unfold curve;apply (div_lt_one (by linarith [hz.2])).mpr;linarith [hz.2]
  refine ⟨z,hz,eq,?_⟩
  have bad (base : ℕ) : ∃ n>base,∃ i : Fin 64,wordFrequency (curve z) n i<n/396 := by
    obtain ⟨n,late,j,jb,cheap,near⟩:=wide (max base 101376)
    have big : 101376≤n := by omega
    have small:=local_area yp ylt jb near cheap
    refine ⟨n,by omega,?_⟩
    by_contra! every
    apply (not_lt_of_ge small)
    apply frequent_expands big
    intro i hi
    exact every ⟨i,hi⟩
  by_contra! ends
  choose cutoff no using ends
  let B:=Finset.univ.sup cutoff
  obtain ⟨n,late,i,low⟩:=bad B
  have ub : cutoff i≤B:=Finset.le_sup (Finset.mem_univ i)
  exact (not_lt_of_ge (no i n (lt_of_le_of_lt ub late))) low
end MinkowskiLocalSlopes.Mesh.Blocks
