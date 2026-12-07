import QuarterPrimeGap110331649
import QuarterTripleShape1024
namespace PowerfulEuclid
private theorem alone {b p : ℕ} (pos : 0<b) (dv : p∣b)
    (allowed : ∀ r∈b.primeFactors,r%8=1) (small : b<17*p) : b=p := by
  obtain ⟨t,h⟩:=dv
  have lt : t<17:=by rw [h,Nat.mul_comm] at small;exact Nat.lt_of_mul_lt_mul_right small
  have tp : 0<t:=by
    by_contra! zero
    have e : t=0:=by omega
    rw [e,Nat.mul_zero] at h;omega
  have table : ∀ n : Fin 17,0<n.val →
      (∀ r : Fin 17,r.val.Prime → r.val∣n.val → r.val%8=1) → n.val=1:=by decide +kernel
  have one:=table ⟨t,lt⟩ tp (fun r pr rd=>allowed _ (Nat.mem_primeFactors.mpr
    ⟨pr,rd.trans (h ▸ dvd_mul_left t p),by omega⟩))
  simpa [show t=1 from one] using h

theorem composite_frontier_110331649 {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    22529≤k ∧ b≤1825617924 ∧ (b≤250000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
    (∀ p∈b.primeFactors, p<250001 ∨ (b=p ∧ 110331649≤p)) ∧
    (∀ a d : ℕ, a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 12288≤d ∧ d≤250000) ∧
    (b.primeFactors.card=3 → 18421489≤b ∧ ∃ a c d : ℕ, Five.Good a ∧ Five.Good c ∧ Five.Good d ∧
      a<c ∧ c<d ∧ b=a*c*d ∧ 1033≤c ∧ 1049≤d ∧ d≤89436) := by
  obtain ⟨lo,cap,span,number,gap,sem⟩:=quarter_to_110331649 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  have one (p : ℕ) (mem : p∈b.primeFactors) : p<250001 ∨ (b=p ∧ 110331649≤p):=by
    rcases gap p mem with low|big
    · exact Or.inl low
    · exact Or.inr ⟨alone (by omega) (Nat.dvd_of_mem_primeFactors mem) allowed (by omega),big⟩
  refine ⟨lo,cap,span,number,one,?_,?_⟩
  · intro a d ap dp ad val large
    refine ⟨sem a d ap dp ad val large,?_⟩
    have mem : d∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨dp,val ▸ dvd_mul_left d a,by omega⟩
    rcases one d mem with low|⟨eqd,_⟩
    · omega
    · have mul:=Nat.mul_le_mul_right d ap.two_le
      have dpos:=dp.pos
      omega
  · intro three
    obtain ⟨_,a,c,d,ap,cp,dp,ac,cd,val,cm,dm⟩:=Three.quarter_triple_shape1024 sq three allowed mod start allowedK xp xy yp cop eq limit
    have cm' : 1033≤c:=by
      have residue:=cp.2
      by_contra! low
      have only : c=1025:=by omega
      exact (by decide +kernel : ¬Nat.Prime 1025) (only ▸ cp.1)
    have dm' : 1049≤d:=by
      have residue:=dp.2
      by_contra! low
      have only : d=1041:=by omega
      exact (by decide +kernel : ¬Nat.Prime 1041) (only ▸ dp.1)
    have amin : 17≤a:=by
      by_contra! small
      have t : ∀ n : Fin 17,n.val.Prime → n.val%8≠1:=by decide +kernel
      exact t ⟨a,small⟩ ap.1 ap.2
    have bound:=Nat.mul_le_mul (Nat.mul_le_mul amin cm') dm'
    exact ⟨val.symm ▸ bound,a,c,d,ap,cp,dp,ac,cd,val,cm',dm',dm⟩
#print axioms composite_frontier_110331649
end PowerfulEuclid
