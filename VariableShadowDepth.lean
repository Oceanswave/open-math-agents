import NondyadicRationalForm
open private MinkowskiSeparation.Shadow.positive_sum from RepeatedMixedBlocks
open private MinkowskiSeparation.Shadow.align MinkowskiSeparation.Shadow.cell_encloses from NondyadicSeparation
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
private theorem append_area {n i w I:ℕ} (word:w < 2^n) (m:ℕ)
    (low:I ≤ (mesh m i).b) (high:I ≤ (mesh m i).d) :
    let s:=mesh (m+n) (i*2^n+w)
    I ≤ s.b ∧ I ≤ s.d ∧ (n+2)*I ≤ s.b+s.d:=by
  induction n generalizing w with
  | zero=>
    have z:w=0:=by simpa using word
    subst w;simp only [Nat.add_zero,pow_zero,Nat.mul_one]
    exact ⟨low,high,by omega⟩
  | succ n ih=>
    have small : w/2 < 2^n:=by rw [pow_succ] at word;omega
    obtain ⟨l,r,area⟩:=ih small
    have shift : i*2^(n+1)=2*(i*2^n):=by rw [pow_succ];ring
    by_cases even:w%2=0
    · have eq:i*2^(n+1)+w=2*(i*2^n+w/2):=by rw [shift];omega
      simp only [eq,show m+(n+1)=m+n+1 by omega,mesh_left,Box.left]
      rw [show n+1+2=n+2+1 by omega,Nat.add_mul,Nat.one_mul]
      exact ⟨l,by omega,by omega⟩
    · have eq:i*2^(n+1)+w=2*(i*2^n+w/2)+1:=by rw [shift];omega
      simp only [eq,show m+(n+1)=m+n+1 by omega,mesh_right,Box.right]
      rw [show n+1+2=n+2+1 by omega,Nat.add_mul,Nat.one_mul]
      exact ⟨by omega,r,by omega⟩

/-- Across two e-bit blocks of a nondyadic rational's expansion, the endpoint
denominators grow by a factor of at least e+2. -/
theorem paired_growth {p q e:ℕ} (qp:0 < q) (large:q < 2^e) (nd:∀ n:ℕ,¬q∣2^n*p)
    (t:ℕ) : (e+2)^t ≤ min (mesh (t*(2*e)) (idx p q (t*(2*e)))).b
      (mesh (t*(2*e)) (idx p q (t*(2*e)))).d:=by
  induction t with
  | zero=>
    simp only [Nat.zero_mul,pow_zero,le_min_iff]
    exact ⟨positive 0 _,positive 0 _⟩
  | succ t ih=>
    let n:=t*(2*e)
    obtain ⟨w,wp,full,id1⟩:=block_digits (n:=n) qp large (nd _)
    obtain ⟨v,vp,full2,id2⟩:=block_digits (n:=n+e) qp large (nd _)
    obtain ⟨l,r⟩:=le_min_iff.mp ih
    have a:=append_area (i:=idx p q n) (show w < 2^e by omega) n l r
    rw [←id1] at a
    have total:=a.2.2
    have pair:=MinkowskiSeparation.Shadow.positive_sum (mixed_words vp full2) (mesh (n+e) (idx p q (n+e)))
    rw [show (t+1)*(2*e)=n+e+e by dsimp [n];ring,id2,mesh_word _ _ _ _ (by omega),pow_succ']
    exact le_min (total.trans pair.1) (total.trans pair.2)

theorem paired_excludes {p q e t:ℕ} (qp:0 < q) (fit:p < q) (large:q < 2^e)
    (nd:∀ n:ℕ,¬q∣2^n*p) (enough:q < (e+2)^t) (late:10*e+3 ≤ 3*(t*(2*e))) :
    let n:=t*(2*e)
    let s:=mesh n (idx p q n)
    ¬(s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m):=by
  dsimp only
  rintro ⟨left,right⟩
  let n:=t*(2*e)
  have lt:idx p q n < 2^n:=by
    apply (Nat.div_lt_iff_lt_mul qp).mpr
    exact Nat.mul_lt_mul_of_pos_left fit (by positivity)
  have lo:idx p q n*q ≤ 2^n*p:=Nat.div_mul_le_self _ _
  have up:2^n*p ≤ (idx p q n+1)*q:=by simpa only [idx,Nat.mul_comm q] using (Nat.lt_mul_div_succ (2^n*p) qp).le
  have cap:=rational_shadow lt qp left (by simpa [n,mesh,Nat.mul_comm] using right) lo up (fib_small large late)
  exact (not_lt_of_ge ((paired_growth qp large nd t).trans cap)) enough

theorem paired_fixed_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (fixed:f x=x) {p q e t:ℕ} (fit:p < q) (large:q < 2^e)
    (nd:∀ n:ℕ,¬q∣2^n*p) (enough:q < (e+2)^t) (late:10*e+3 ≤ 3*(t*(2*e))) :
    1/((q:ℝ)*2^(t*(2*e))) ≤ |x-(p:ℝ)/q|:=by
  by_contra! near
  have qp:0 < q:=by omega
  obtain ⟨i,_,left,right,lo,up⟩:=locate hf hx (t*(2*e))
  rw [fixed] at lo up
  have ix:=MinkowskiSeparation.Shadow.align qp (nd _) lo up near
  subst i
  exact paired_excludes qp fit large nd enough late (MinkowskiSeparation.Shadow.cell_encloses left right lo up)
#print axioms paired_growth
#print axioms paired_fixed_gap
end MinkowskiSeparation.Shadow

