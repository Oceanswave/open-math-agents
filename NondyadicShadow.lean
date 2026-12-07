import PeriodicPrefixCutoff
open private MinkowskiSeparation.Shadow.positive_sum from RepeatedMixedBlocks
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth
def idx (p q n:ℕ):ℕ:=2^n*p/q
/-- The next e binary digits of p/q include both bits once 2^e>q, whenever the remainder is nonzero. -/
theorem block_digits {p q n e:ℕ} (qp:0 < q) (large:q < 2^e) (nz:¬q∣2^n*p) :
    ∃ w:ℕ,0 < w ∧ w+1 < 2^e ∧ idx p q (n+e)=idx p q n*2^e+w:=by
  let r:=2^n*p%q
  have rp : 0 < r:=by
    by_contra! none
    apply nz
    exact Nat.dvd_of_mod_eq_zero (by change r=0;omega)
  have rq : r < q:=Nat.mod_lt _ qp
  let M:ℕ:=2^e
  let w:=M*r/q
  have wp : 1 ≤ w:=by
    apply (Nat.le_div_iff_mul_le qp).mpr
    have h:=Nat.mul_le_mul_left M (show 1≤r by omega)
    dsimp [M] at *;simp only [Nat.mul_one,Nat.one_mul] at *;omega
  have rem : w*q ≤ M*r:=Nat.div_mul_le_self _ _
  have sp : w+1 < M:=by
    by_contra! many
    have h:=Nat.mul_le_mul_right q many
    have high:=Nat.mul_le_mul_left M (show r+1≤q by omega)
    nlinarith only [h,rem,high,show q<M from large]
  refine ⟨w,wp,sp,?_⟩
  have divmod : r+q*idx p q n=2^n*p:=Nat.mod_add_div _ _
  have parts : 2^(n+e)*p=M*r+(idx p q n*M)*q:=by
    rw [pow_add];dsimp [M];nlinarith only [congrArg (·*(2^e)) divmod]
  unfold idx at ⊢
  rw [parts,Nat.add_mul_div_right _ _ qp]
  exact Nat.add_comm .. 

theorem all_den_grow {p q e:ℕ} (qp:0 < q) (large:q < 2^e) (nondyadic:∀ n:ℕ,¬q∣2^n*p)
    (t:ℕ) : 2^t ≤ min (mesh (t*e) (idx p q (t*e))).b (mesh (t*e) (idx p q (t*e))).d:=by
  induction t with
  | zero=>
    simp only [Nat.zero_mul,pow_zero,le_min_iff]
    exact ⟨positive 0 _,positive 0 _⟩
  | succ t ih=>
    obtain ⟨w,wp,ws,ix⟩:=block_digits (n:=t*e) qp large (nondyadic _)
    rw [Nat.succ_mul,ix,mesh_word _ _ _ _ (by omega),pow_succ]
    obtain ⟨b,d⟩:=le_min_iff.mp ih
    obtain ⟨x,y⟩:=MinkowskiSeparation.Shadow.positive_sum (mixed_words wp ws) (mesh (t*e) (idx p q (t*e)))
    apply le_min <;> omega

theorem nondyadic_diagonal {p q e:ℕ} (qp:0 < q) (fit:p < q) (large:q < 2^e)
    (four:4 ≤ e) (nondyadic:∀ n:ℕ,¬q∣2^n*p) :
    let s:=mesh (e*e) (idx p q (e*e))
    ¬(s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m):=by
  dsimp only
  rintro ⟨left,right⟩
  let n:=e*e
  have lt:idx p q n < 2^n:=by
    apply (Nat.div_lt_iff_lt_mul qp).mpr
    exact Nat.mul_lt_mul_of_pos_left fit (by positivity)
  have lo : idx p q n*q ≤ 2^n*p:=Nat.div_mul_le_self _ _
  have up : 2^n*p ≤ (idx p q n+1)*q:=by simpa only [idx,Nat.mul_comm q] using (Nat.lt_mul_div_succ (2^n*p) qp).le
  have late:10*e+3 ≤ 3*n:=by
    have h:=Nat.mul_le_mul_left e four
    dsimp [n];nlinarith only [h,four]
  have cap:=rational_shadow lt qp left (by simpa [mesh,Nat.mul_comm] using right) lo up (fib_small large late)
  have low:=all_den_grow qp large nondyadic e
  exact (not_lt_of_ge (low.trans cap)) large
theorem nondyadic_exclusion {p q e:ℕ} (qp:0 < q) (fit:p < q) (large:q < 2^e)
    (four:4 ≤ e) (nondyadic:∀ n:ℕ,¬q∣2^n*p) :
    ¬ Live (mesh (e*e) (idx p q (e*e))):=fun h=>nondyadic_diagonal qp fit large four nondyadic h.2
#print axioms nondyadic_exclusion
end MinkowskiSeparation.Shadow

