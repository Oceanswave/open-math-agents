import FareyReturnCoding
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

def increment (Q:ℕ→ℤ) (b:ℕ):ℤ:=Q (b+1)-Q b

theorem late_symbol {k L:ℤ} (kp:0<k) (kl:k<L):
    profile k L k (L-1)-profile k L k (L-2)=1 ∧
    profile k L (k-1) (L-1)-profile k L (k-1) (L-2)=0:=by
  have lp:=kp.trans kl
  have a:profile k L k (L-1)=k:=by
    unfold profile;rw [show k+(L-1)*k=k*L by ring,Int.mul_ediv_cancel _ lp.ne']
  have b:profile k L k (L-2)=k-1:=by
    unfold profile;apply (Int.ediv_eq_iff_of_pos lp).mpr
    constructor <;> nlinarith only [kp,kl]
  have c:profile k L (k-1) (L-1)=k-1:=by
    unfold profile;apply (Int.ediv_eq_iff_of_pos lp).mpr
    constructor <;> nlinarith only [lp]
  have d:profile k L (k-1) (L-2)=k-1:=by
    unfold profile;apply (Int.ediv_eq_iff_of_pos lp).mpr
    constructor <;> nlinarith only [kp,kl]
  rw [a,b,c,d];omega

private theorem upper_last {a:ℤ} {m b:ℕ} {Q:ℕ→ℤ} (mp:0 < m) (ap:0<a) (am:a ≤ m)
    (word:∀t ≤ m,subcounts Q b t=(((t:ℤ)+1)*a-1)/m):increment Q (b+(m-1))=1:=by
  have M:0<(m:ℤ):=by exact_mod_cast mp
  have one:=word m le_rfl
  have two:=word (m-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at two
  have last:(((m:ℤ)+1)*a-1)/m=a:=by
    apply (Int.ediv_eq_iff_of_pos M).mpr
    constructor <;> nlinarith only [ap,am]
  have prev:(((m:ℤ)-1+1)*a-1)/m=a-1:=by
    apply (Int.ediv_eq_iff_of_pos M).mpr
    constructor <;> nlinarith only [M]
  rw [last] at one;rw [prev] at two
  unfold subcounts at one two
  unfold increment
  rw [show b+(m-1)+1=b+m by omega]
  omega

private theorem lower_last {a:ℤ} {m b:ℕ} {Q:ℕ→ℤ} (mp:0 < m) (ap:0≤a) (am:a < m)
    (word:∀t ≤ m,subcounts Q b t=(((t:ℤ)+1)*a)/m):increment Q (b+(m-1))=0:=by
  have M:0<(m:ℤ):=by exact_mod_cast mp
  have one:=word m le_rfl
  have two:=word (m-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at two
  have last:(((m:ℤ)+1)*a)/m=a:=by
    apply (Int.ediv_eq_iff_of_pos M).mpr
    constructor <;> nlinarith only [ap,am]
  have prev:(((m:ℤ)-1+1)*a)/m=a:=by
    apply (Int.ediv_eq_iff_of_pos M).mpr
    constructor <;> nlinarith only [M]
  rw [last] at one;rw [prev] at two
  unfold subcounts at one two
  unfold increment
  rw [show b+(m-1)+1=b+m by omega]
  omega

private theorem same_coding {k:ℤ} {L z:ℕ} {Q:ℕ→ℤ} {h:ℤ} (two:2≤L)
    (word:∀t<L,profile k L h t=subcounts Q z t):
    increment Q (z+(L-2))=profile k L h ((L:ℤ)-1)-profile k L h ((L:ℤ)-2):=by
  have top:=word (L-1) (by omega)
  have bot:=word (L-2) (by omega)
  rw [Nat.cast_sub (by omega : 1≤L),Nat.cast_one] at top
  rw [Nat.cast_sub two,Nat.cast_ofNat] at bot
  rw [top,bot];unfold subcounts increment
  rw [show z+(L-2)+1=z+(L-1) by omega]
  ring

theorem return_sides {α:ℝ} (x:FareyBracket α) (irr:Irrational α)
    (ap:0<x.a) (am:x.a≤x.m) (bp:0≤x.b) (bn:x.b<x.n) (mh:2≤x.m)
    {Q:ℕ→ℤ} (legal:shortCounts α Q (x.m+x.n)):
    ∃H:ℕ→ℤ,(∀z:ℕ,∃j<x.m+x.n,central (x.a+x.b) (H (z+j))) ∧
      ∀z:ℕ,central (x.a+x.b) (H z) →
      ∃r:ℕ,central (x.a+x.b) (H (z+r)) ∧ (∀j:ℕ,0<j → j<r → ¬central (x.a+x.b) (H (z+j))) ∧
        ((H z=x.a+x.b ∧ r=x.m ∧ increment Q (z+(x.m+x.n-2))=1 ∧ increment Q (z+(r-1))=1) ∨
        (H z=x.a+x.b-1 ∧ r=x.n ∧ increment Q (z+(x.m+x.n-2))=0 ∧ increment Q (z+(r-1))=0)):=by
  have kp:0<x.a+x.b:=by omega
  have kl:x.a+x.b<(x.m+x.n:ℕ):=by omega
  obtain ⟨H,_,words,entry,coding⟩:=legal_return_coding x irr kp kl mh legal
  refine ⟨H,entry,fun z cent=>?_⟩
  obtain ⟨r,hit,first,kind⟩:=coding z cent
  refine ⟨r,hit,first,?_⟩
  have bits:=same_coding (by omega : 2≤x.m+x.n) (words z)
  obtain ⟨one,zero⟩:=late_symbol kp kl
  rcases kind with ⟨up,rfl,word⟩|⟨down,rfl,word⟩
  · exact Or.inl ⟨up,rfl,by simpa only [up,one] using bits,upper_last x.mp ap am word⟩
  · exact Or.inr ⟨down,rfl,by simpa only [down,zero] using bits,lower_last x.np bp bn word⟩
#print axioms late_symbol
#print axioms return_sides
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

