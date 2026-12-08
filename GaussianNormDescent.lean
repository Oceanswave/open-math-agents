import Mathlib
namespace PowerfulGaussian

structure SplitPrime where
  p : ℕ
  a : ℤ
  b : ℤ
  prime : p.Prime
  norm_eq : a^2+b^2=p
  nonzero : ¬(p:ℤ)∣b

def norm (z:ℤ×ℤ) := z.1^2+z.2^2
def mul (a b:ℤ) (z:ℤ×ℤ) : ℤ×ℤ := (a*z.1-b*z.2,b*z.1+a*z.2)

theorem norm_mul (a b:ℤ) (z:ℤ×ℤ) : norm (mul a b z)=(a^2+b^2)*norm z := by
  unfold norm mul;ring

theorem SplitPrime.divide (q:SplitPrime) {X Y k:ℤ} (eq:X^2+Y^2=q.p*k) :
    ∃ s:ℤ,(s=q.b ∨ s= -q.b) ∧ ∃ u:ℤ×ℤ,norm u=k ∧ (X,Y)=mul q.a s u := by
  letI : Fact q.p.Prime:=⟨q.prime⟩
  have div:(q.p:ℤ)∣X^2+Y^2:=⟨k,eq⟩
  have ediv:(q.p:ℤ)∣q.a^2+q.b^2:=q.norm_eq ▸ dvd_refl _
  have ed:((q.a:ZMod q.p)^2+(q.b:ZMod q.p)^2)=0:=by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ediv
  have zd:((X:ZMod q.p)^2+(Y:ZMod q.p)^2)=0:=by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  have prod_:((q.a:ZMod q.p)*X+q.b*Y)*(q.a*X-q.b*Y)=0:=by
    linear_combination (q.a:ZMod q.p)^2*zd-(Y:ZMod q.p)^2*ed
  obtain ⟨s,sign,r1⟩:∃ s:ℤ,(s=q.b ∨ s= -q.b) ∧ (q.a:ZMod q.p)*X+s*Y=0:=by
    rcases mul_eq_zero.mp prod_ with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · refine ⟨_,Or.inr rfl,?_⟩;push_cast;linear_combination h
  have ns:q.a^2+s^2=(q.p:ℤ):=by rcases sign with h|h <;> simpa [h] using q.norm_eq
  have s0:(s:ZMod q.p)≠0:=by
    have b0:=mt (ZMod.intCast_zmod_eq_zero_iff_dvd q.b q.p).mp q.nonzero
    rcases sign with h|h <;> simp [h,b0]
  have vz:(q.a:ZMod q.p)^2+s^2=0:=by
    have d:(q.p:ℤ)∣q.a^2+s^2:=ns ▸ dvd_refl _
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have r2:(q.a:ZMod q.p)*Y-s*X=0:=by
    apply (mul_eq_zero.mp (show (s:ZMod q.p)*(q.a*Y-s*X)=0 by
      linear_combination (q.a:ZMod q.p)*r1-(X:ZMod q.p)*vz)).resolve_left s0
  have du:(q.p:ℤ)∣q.a*X+s*Y:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using r1)
  have dv:(q.p:ℤ)∣q.a*Y-s*X:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using r2)
  obtain ⟨u,hu⟩:=du
  obtain ⟨v,hv⟩:=dv
  have nz:(q.p:ℤ)≠0:=by exact_mod_cast q.prime.ne_zero
  have ex:X=q.a*u-s*v:=by
    apply mul_left_cancel₀ nz
    linear_combination -X*ns+q.a*hu-s*hv
  have ey:Y=s*u+q.a*v:=by
    apply mul_left_cancel₀ nz
    linear_combination -Y*ns+s*hu+q.a*hv
  have rep:(X,Y)=mul q.a s (u,v):=Prod.ext ex ey
  refine ⟨s,sign,(u,v),?_,rep⟩
  apply mul_left_cancel₀ nz
  calc
    (q.p:ℤ)*norm (u,v)=norm (mul q.a s (u,v)):=by rw [norm_mul,ns]
    _=q.p*k:=by rw [←rep];exact eq

def size : List SplitPrime → ℤ
  | []=>1
  | q::qs=>q.p*size qs

def forms : List SplitPrime → List (ℤ×ℤ)
  | []=>[(1,0),(-1,0),(0,1),(0,-1)]
  | q::qs=>(forms qs).flatMap fun z=>[mul q.a q.b z,mul q.a (-q.b) z]

theorem forms_complete (qs:List SplitPrime) (z:ℤ×ℤ) : norm z=size qs ↔ z∈forms qs := by
  induction qs generalizing z with
  | nil=>
    obtain ⟨X,Y⟩:=z
    simp only [size,norm,forms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · intro h
      have cap (a b:ℤ) (v:a^2+b^2=1) : -1≤a ∧ a≤1:=by
        constructor <;> by_contra! g
        · have lo:a≤ -2:=by omega
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a+2≤0 by omega) (show a-2≤0 by omega),sq_nonneg b]
        · have lo:2≤a:=by omega
          nlinarith [mul_nonneg (show 0≤a+2 by omega) (show 0≤a-2 by omega),sq_nonneg b]
      obtain ⟨a,b⟩:=cap X Y h
      obtain ⟨c,d⟩:=cap Y X (by linarith only [h])
      interval_cases X <;> interval_cases Y <;> norm_num at *
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  | cons q qs ih=>
    constructor
    · intro h
      obtain ⟨s,sign,u,eq,rep⟩:=q.divide h
      rw [show z=(z.1,z.2) by rfl,rep]
      apply List.mem_flatMap.mpr
      exact ⟨u,(ih u).mp eq,by rcases sign with w|w <;> simp [w]⟩
    · intro hit
      obtain ⟨u,mem,h⟩:=List.mem_flatMap.mp hit
      have eq:=(ih u).mpr mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [size,norm_mul,eq,q.norm_eq]

#print axioms SplitPrime.divide
#print axioms forms_complete
end PowerfulGaussian

