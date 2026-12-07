import NetworkRead
namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide Finset

private theorem index_bound {x w i : ℕ} (fit : x<2^w) (hit : x.testBit i=true) : i<w := by
  by_contra! out
  have zero:=Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) out))
  rw [zero] at hit;contradiction

theorem sum_projections {M len x : ℕ} {word : ℕ→ℕ} (mp : 0<M) (size : len<4294967295) (fitx : x<2^len)
    (bounds : ∀ r<M,word r<2^(Project.width M len r) ∧ Project.width M len r<4294967295)
    (agree : ∀ r<M,∀ i, M*i+r<len → (word r).testBit i=x.testBit (M*i+r)) :
    ones len x=∑ r∈Finset.range M,ones (Project.width M len r) (word r) := by
  rw [ones_eq _ _ fitx size,←card_bits,Finset.card_eq_sum_card_fiberwise (f:=fun q : ℕ=>q%M) (t:=Finset.range M) (fun q _ => Finset.mem_range.mpr (Nat.mod_lt _ mp))]
  apply Finset.sum_congr rfl
  intro r mem
  have rp:= Finset.mem_range.mp mem
  obtain ⟨fits,small⟩:=bounds r rp
  rw [ones_eq _ _ fits small,←card_bits]
  apply Finset.card_bij (fun q _ => q/M)
  · intro q member
    obtain ⟨hit,res⟩:=Finset.mem_filter.mp member
    have id : M*(q/M)+r=q := by have h:=Nat.mod_add_div q M;omega
    apply mem_bits.mpr
    rw [agree r rp _ (by rw [id];exact index_bound fitx (mem_bits.mp hit)),id]
    exact mem_bits.mp hit
  · intro a ha b hb eq
    have r1:=(Finset.mem_filter.mp ha).2
    have r2:=(Finset.mem_filter.mp hb).2
    have h1:=Nat.mod_add_div a M
    have h2:=Nat.mod_add_div b M
    rw [eq] at h1;omega
  · intro i lit
    have wi:=index_bound fits (mem_bits.mp lit)
    have room:=(Project.width_iff mp rp).mp wi
    refine ⟨M*i+r,Finset.mem_filter.mpr ⟨mem_bits.mpr ?_,?_⟩,?_⟩
    · rw [←agree r rp i room];exact mem_bits.mp lit
    · simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
    · rw [Nat.add_comm,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]

private def Fits (a : List ℕ×Layer) := ∀ j,val a.1 j < 2^(select a.2 j).2
private theorem step_fits (c : Circuit) (w old : Layer) (xs : List ℕ) : Fits (next c w old xs,w) := by
  intro j
  by_cases yes : j<c.length
  · have cell : val (next c w old xs) j=combine (c.get ⟨j,yes⟩) (select w j) old xs := by simp [val,next,yes]
    change val (next c w old xs) j<_
    rw [cell,combine]
    split
    next => exact Nat.two_pow_pos _
    next => exact cap_fit _ _
  · simp [val,next,show c.length≤j by omega,Nat.two_pow_pos]
private theorem all_fit (fs : List Frame) : Fits (words fs,finalWin fs) := by
  have eq (ls : List Frame) (a : List ℕ×Layer) :
      (ls.foldl (fun (a : List ℕ×Layer) f => (next f.1 f.2.2 a.2 a.1,f.2.2)) a).2=ls.foldl (fun _ f=>f.2.2) a.2 := by
    induction ls generalizing a with
    | nil => rfl
    | cons f ls ih => exact ih _
  have go (ls : List Frame) (a : List ℕ×Layer) (h : Fits a) :
      Fits (ls.foldl (fun (a : List ℕ×Layer) f => (next f.1 f.2.2 a.2 a.1,f.2.2)) a) := by
    induction ls generalizing a with
    | nil => exact h
    | cons f ls ih => exact ih _ (step_fits _ _ _ _)
  have init : Fits ([1],root) := by intro j;cases j <;> simp [val,select,root]
  intro j
  have hh:=go fs _ init j
  rw [eq fs] at hh
  exact hh

theorem residue_fits {M j k L R t len : ℕ} (cj : Certified j M L R ((L+t)%M)) (ck : Certified k M L R ((L+t)%M))
    (length : Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M)=Project.width M len t) :
    residueWord M j k L R t<2^(Project.width M len t) := by
  rw [residueWord,unionWord_eq]
  apply Nat.or_lt_two_pow
  · have h:=all_fit (notes j M L R ((L+t)%M) FullCountInput.inputs) (j*M+(L+t)%M)
    change output j M L R ((L+t)%M) FullCountInput.inputs<2^(select _ _).2 at h
    rwa [cj.2,length] at h
  · have h:=all_fit (notes k M L R ((L+t)%M) FullCountInput.inputs) (k*M+(L+t)%M)
    change output k M L R ((L+t)%M) FullCountInput.inputs<2^(select _ _).2 at h
    rwa [ck.2,length] at h
end PrimeFourthUniversal.Cross.Net
