import BinaryRepeatApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection MinkowskiLocalSlopes.Mesh

theorem flipped_block (s:ℕ→Bool) (m n:ℕ):block (fun j=> !s j) m n+block s m n+1=2^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [block.eq_2,block.eq_2,pow_succ];cases v:s (m+n) <;> simp [v] <;> omega

theorem shifted_block (s:ℕ→Bool) (T m n:ℕ):block (fun j=>s (T+j)) m n=block s (T+m) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [block,ih,Nat.add_assoc]

def thickTail (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,Mixed s m (m+8)

theorem dense_tail {s:ℕ→Bool} (space_:zeroSpacing s 4 6) (rec_:recurrentDigits s):thickTail s:=by
  obtain ⟨T,gaps⟩:=space_
  obtain ⟨Z,zt,zero⟩:=rec_ T false
  have covered (j:ℕ) (late:Z≤j):∃ i:ℕ,Z≤ i ∧ i≤j ∧ s i=false ∧ j < i+6:=by
    induction j,late using Nat.le_induction with
    | base=>exact ⟨Z,le_rfl,le_rfl,zero,by omega⟩
    | succ j late ih=>
      obtain ⟨i,zi,ij,iz,near⟩:=ih
      obtain ⟨d,dl,du,last,_⟩:=gaps i (by omega) iz
      by_cases past:i+d≤j+1
      · exact ⟨i+d,by omega,past,last,by omega⟩
      · exact ⟨i,zi,by omega,iz,by omega⟩
  refine ⟨Z,?_⟩
  intro m late v
  obtain ⟨i,zi,ia,iz,close⟩:=covered (m+5) (by omega)
  obtain ⟨d,dl,_,_,next⟩:=gaps i (by omega) iz
  cases v
  · exact ⟨i,by omega,by omega,iz⟩
  · exact ⟨i+1,by omega,by omega,next 1 (by decide) (by omega)⟩

/-- At each requested excess, one finite horizon suffices for every surviving binary word. -/
def finiteRepeatTest:Prop:=∀ C:ℕ,∃ h:ℕ,∀ s:ℕ→Bool,
  (∀ m n:ℕ,m+n≤h → ∀ l k:Fin (2^n+1),¬above n l.val (block s m n) k.val) →
  (∀ m:ℕ,m+8≤h → Mixed s m (m+8)) →
  ∃ a b t:ℕ,a < b ∧ b+t≤h ∧ b+C≤t ∧ block s a t=block s b t

theorem excessive_of_test (test:finiteRepeatTest) {s:ℕ→Bool}
    (support:∃ T:ℕ,∀ m≥T,∀ n l k:ℕ,¬above n l (block s m n) k)
    (dense:thickTail s) (C:ℕ):
    ∃ a b t:ℕ,a < b ∧ b+C≤t ∧ block s a t=block s b t:=by
  obtain ⟨T,free_⟩:=support
  obtain ⟨B,full⟩:=dense
  let P:=max T B
  have tp:T≤P:=le_max_left ..;have bp:B≤P:=le_max_right ..
  obtain ⟨h,all_⟩:=test (P+C)
  let shifted:=fun j=>s (P+j)
  have safe (m n:ℕ) (_:m+n≤h) (l k:Fin (2^n+1)):¬above n l.val (block shifted m n) k.val:=by
    change ¬above n l.val (block (fun j=>s (P+j)) m n) k.val
    rw [shifted_block];exact free_ _ (by omega) n _ _
  have mix (m:ℕ) (_:m+8≤h):Mixed shifted m (m+8):=by
    intro v;obtain ⟨i,low,up,val⟩:=full (P+m) (by omega) v
    refine ⟨i-P,by omega,by omega,?_⟩
    dsimp [shifted];rwa [Nat.add_sub_of_le (by omega : P≤ i)]
  obtain ⟨a,b,t,ab,_,far,eq⟩:=all_ shifted safe mix
  refine ⟨P+a,P+b,t,by omega,by omega,?_⟩
  simpa only [shifted,shifted_block] using eq

theorem no_local_max_of_test (test:finiteRepeatTest) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {x:ℝ} (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (bad:BadlyApproximable x):
    ¬IsLocalMax (fun t=>f t-t) x:=by
  intro peak
  have rec_:=nondyadic_recurrent unit.1 nd
  obtain ⟨C,bound⟩:=bounded_repeat_excess unit.1 bad
  have dense:=dense_tail (oriented_spacing (max_forbidden hf unit fx nd peak) rec_) rec_
  obtain ⟨a,b,t,ab,far,eq⟩:=excessive_of_test test (supporting_blocks hf unit fx nd peak) dense C
  exact (not_lt_of_ge far) (bound a b t ab eq)

#print axioms excessive_of_test
#print axioms no_local_max_of_test
end MinkowskiSeparation.MixedGrowth.Chords

