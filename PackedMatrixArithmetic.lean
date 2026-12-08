import AlignedOctetFarey
namespace MinkowskiSeparation.Jump

def radix:ℕ:=2^129
def Word.pack (w:Word):ℕ:=(w.a+radix*w.b)+radix^2*(w.c+radix*w.d)
def unpack (k m v:ℕ):Word:=
  let lo:=v%radix^2
  let hi:=v >>> 258
  ⟨lo%radix,lo >>> 129,hi%radix,hi >>> 129,k,m⟩

def packedProduct (l r:ℕ):ℕ:=
  let a:=l%radix^2
  let b:=l >>> 258
  let lo:=r%radix^2
  let hi:=r >>> 258
  a*(lo%radix+((hi%radix) <<< 258))+
    b*((lo >>> 129)+((hi >>> 129) <<< 258))

def RowBound (w:Word):Prop:=w.a+w.b≤w.m ∧ w.c+w.d≤w.m

instance (w:Word):Decidable (RowBound w):=by unfold RowBound;infer_instance

theorem merge_row_bound {l r:Word} (L:RowBound l) (R:RowBound r):RowBound (l.merge r):=by
  obtain ⟨L1,L2⟩:=L
  obtain ⟨R1,R2⟩:=R
  unfold RowBound Word.merge
  constructor
  · nlinarith only [Nat.mul_le_mul_right r.a L1,Nat.mul_le_mul_right r.b L2,Nat.mul_le_mul_left l.m R1]
  · nlinarith only [Nat.mul_le_mul_right r.c L1,Nat.mul_le_mul_right r.d L2,Nat.mul_le_mul_left l.m R2]

theorem separate {q a b:ℕ} (less:a<q):
    (a+q*b)%q=a ∧ (a+q*b)/q=b:=by
  have qp:0<q:=by omega
  simp [Nat.mod_eq_of_lt less,Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt less]

theorem packed_fields (w:Word) (bounds:RowBound w) (small:w.m<radix):
    w.pack%radix^2=w.a+radix*w.b ∧
    w.pack >>> 258=w.c+radix*w.d ∧
    (w.a+radix*w.b)%radix=w.a ∧ (w.a+radix*w.b) >>> 129=w.b ∧
    (w.c+radix*w.d)%radix=w.c ∧ (w.c+radix*w.d) >>> 129=w.d:=by
  obtain ⟨L,R⟩:=bounds
  have A:w.a<radix:=by omega
  have B:w.b<radix:=by omega
  have C:w.c<radix:=by omega
  have lo:w.a+radix*w.b<radix^2:=by nlinarith only [A,Nat.mul_le_mul_left radix (show w.b+1≤radix by omega)]
  have pair:=separate (b:=w.c+radix*w.d) lo
  have one:=separate (b:=w.b) A
  have two:=separate (b:=w.d) C
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  change w.pack%radix^2=_ ∧ w.pack/(2^258)=_ ∧ _%radix=_ ∧ _/radix=_ ∧ _%radix=_ ∧ _/radix=_
  rw [show (2:ℕ)^258=radix^2 by decide +kernel]
  exact ⟨pair.1,pair.2,one.1,one.2,two.1,two.2⟩

theorem packed_merge (l r:Word) (L:RowBound l) (R:RowBound r) (lm:l.m<radix) (rm:r.m<radix):
    packedProduct l.pack r.pack=(l.merge r).pack:=by
  obtain ⟨l0,l1,_,_,_,_⟩:=packed_fields l L lm
  obtain ⟨r0,r1,a,b,c,d⟩:=packed_fields r R rm
  dsimp only [packedProduct]
  rw [l0,l1,r0,r1,a,b,c,d,Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (2:ℕ)^258=radix^2 by decide +kernel]
  unfold Word.pack Word.merge
  ring

theorem unpack_pack (w:Word) (h:RowBound w) (small:w.m<radix):
    unpack w.j w.m w.pack=w:=by
  obtain ⟨l,r,a,b,c,d⟩:=packed_fields w h small
  dsimp only [unpack]
  rw [l,r,a,b,c,d]

def Good (n k:ℕ) (w:Word):Prop:=w.Valid ∧ w.m=2^n ∧ w.j=k ∧ RowBound w

theorem good_merge {m n i j:ℕ} {l r:Word} (L:Good m i l) (R:Good n j r):
    Good (m+n) (i*2^n+j) (l.merge r):=by
  obtain ⟨lv,lm,li,lb⟩:=L
  obtain ⟨rv,rm,ri,rb⟩:=R
  exact ⟨merge_valid lv rv rfl,by change l.m*r.m=_;rw [lm,rm,pow_add],
    by change l.j*r.m+r.j=_;rw [li,rm,ri],merge_row_bound lb rb⟩

theorem short_good {n k:ℕ} (lt:k<2^n):Good n k (short n k):=by
  induction n generalizing k with
  | zero=>
    have eq:k=0:=by simpa using (Nat.eq_zero_of_le_zero (by simpa using lt))
    subst k
    exact ⟨computed (depth:=0) (n:=0) (k:=0) rfl,rfl,rfl,by decide +kernel⟩
  | succ n ih=>
    have bound:k/2<2^n:=by rw [pow_succ] at lt;omega
    have prev:=ih bound
    rw [short]
    split
    · rename_i even
      have bit:Good 1 0 lbit:=⟨computed (depth:=0) (n:=1) (k:=0) (by decide +kernel),rfl,rfl,by decide +kernel⟩
      simpa [show k/2*2+k%2=k by omega,show k/2*2=k by omega] using good_merge prev bit
    · rename_i odd
      have bit:Good 1 1 rbit:=⟨computed (depth:=0) (n:=1) (k:=1) (by decide +kernel),rfl,rfl,by decide +kernel⟩
      simpa [show k/2*2+1=k by omega] using good_merge prev bit

#print axioms packed_merge
#print axioms short_good
end MinkowskiSeparation.Jump

