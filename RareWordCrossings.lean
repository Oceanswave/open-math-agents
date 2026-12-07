import RareWordSavings
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820

theorem index_truncate (y : ℝ) (s t : ℕ) : indexAt y (s+t)/2^t=indexAt y s := by
  unfold indexAt
  rw [←Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

private theorem count_prefix (i m r j : ℕ) :
    (digits m (j/64^r)).count i ≤ (digits (m+r) j).count i := by
  induction r generalizing j with
  | zero=>simp
  | succ r ih=>
    have prev:=ih (j/64)
    have den : 64^(r+1)=64*64^r := by rw [pow_succ,Nat.mul_comm]
    rw [den,←Nat.div_div_eq_div_mul,show m+(r+1)=m+r+1 by omega,digits,List.count_cons]
    omega

def rarePrefixes (i B : ℕ) := (Finset.range (64^(66*B))).filter fun j=>(digits (66*B) j).count i ≤ B

theorem recurring_prefix {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ∃ i : Fin 64, ∀ base : ℕ,
      ∃ B>base, indexAt (curve z) (396*B)∈rarePrefixes i B := by
  obtain ⟨z,hz,eq,i,rare⟩:=recurring_rare_word hf hx hy xy cx cy
  refine ⟨z,hz,eq,i,?_⟩
  intro base
  obtain ⟨n,late,small⟩:=rare (396*(base+1))
  let B:=n/396
  let r:=n/6-66*B
  have depth : n/6=66*B+r := by dsimp [r,B];omega
  have bits : n=396*B+6*r+n%6 := by dsimp [r,B];omega
  let j:=indexAt (curve z) n/2^(n%6)
  change (digits (n/6) j).count i.val<B at small
  have cut:=count_prefix i (66*B) r j
  rw [←depth] at cut
  have word : 64^r=2^(6*r) := by rw [pow_mul];rfl
  have pref : j/64^r=indexAt (curve z) (396*B) := by
    dsimp [j]
    rw [word,show indexAt (curve z) n=indexAt (curve z) ((396*B+6*r)+n%6) by rw [←bits],
      index_truncate,index_truncate]
  rw [pref] at cut
  refine ⟨B,by dsimp [B];omega,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,cut.trans small.le⟩⟩
  have pos : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have ltOne : curve z<1 := by unfold curve;apply (div_lt_one (by linarith [hz.2])).mpr;linarith [hz.2]
  have bound : indexAt (curve z) (396*B)<2^(396*B) := by
    apply (Nat.floor_lt (mul_nonneg (by positivity) pos)).mpr
    push_cast
    simpa only [mul_one] using mul_lt_mul_of_pos_left ltOne (show (0:ℝ)<2^(396*B) by positivity)
  convert bound using 1
  rw [show 396*B=6*(66*B) by omega,pow_mul (2:ℕ) 6 (66*B)]
  rfl

theorem rare_prefix_card (i : Fin 64) (B : ℕ) :
    (rarePrefixes i B).card*(31*32^65)^B≤(2047^66)^B := sixty_six_blocks i.isLt B
end MinkowskiLocalSlopes.Mesh.Blocks

