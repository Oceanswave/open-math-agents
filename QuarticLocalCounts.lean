import QuarticRootLifting
import Hensel
open private OMA.R_mo_191889_R1.prime_residue OMA.R_mo_191889_R1.not_four from OMAReductions.R_mo_191889_R1
namespace PowerfulEuclid.EqualityCase

abbrev Root (m:ℕ):= {r:ZMod m // r^4= -1}

theorem val_norm_divides {m:ℕ} [NeZero m] (r:Root m):m∣r.val.val^4+1:=by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val,r.property];ring

theorem prime_power_four_roots {p e:ℕ} (prime:p.Prime) (mod_:p%8=1) (ep:0<e):
    Nat.card (Root (p^e))=4:=by
  classical
  letI:NeZero (p^e):=⟨pow_ne_zero _ prime.ne_zero⟩
  have odd:p≠2:=by rintro rfl;norm_num at mod_
  have pp:2 < p:=lt_of_le_of_ne prime.two_le odd.symm
  letI:Fact (2 < p^e):=⟨pp.trans_le (Nat.le_self_pow ep.ne' p)⟩
  obtain ⟨v,dv⟩:=prime_power_root (e:=e) prime mod_
  let r:ZMod (p^e):=v
  have zr:r^4= -1:=by
    have z:((v^4+1:ℕ):ZMod (p^e))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at z;change (v:ZMod (p^e))^4= -1;linear_combination z
  have ord:orderOf r=8:=by
    apply orderOf_eq_prime_pow (p:=2) (n:=2)
    · change r^4≠1;rw [zr];exact ZMod.neg_one_ne_one
    · change r^8=1;rw [show 8=4*2 by decide,pow_mul,zr];norm_num
  let I:Finset ℕ:={1,3,5,7}
  let R:Finset (ZMod (p^e)):=I.image (fun i=>r^i)
  have five:r^5= -r:=by rw [show 5=4+1 by decide,pow_add,zr];simp
  have seven:r^7= -(r^3):=by rw [show 7=4+3 by decide,pow_add,zr];simp
  have cube:(r^3)^4= -1:=by rw [←pow_mul,show 3*4=4*3 by decide,pow_mul,zr];norm_num
  have set_:R=Finset.univ.filter (fun x:ZMod (p^e)=>x^4= -1):=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      simp [I] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simp [zr,cube,five,seven,show Even (4:ℕ) by decide,(show Even (4:ℕ) by decide).neg_pow]
    · intro h
      rcases PowerfulHensel.four_roots_prime_power prime odd ep h zr with a|b|c|d
      · exact Finset.mem_image.mpr ⟨1,by simp [I],by simpa using a.symm⟩
      · exact Finset.mem_image.mpr ⟨5,by simp [I],five.trans b.symm⟩
      · exact Finset.mem_image.mpr ⟨3,by simp [I],c.symm⟩
      · exact Finset.mem_image.mpr ⟨7,by simp [I],seven.trans d.symm⟩
  have low {i:ℕ} (in_:i∈I):i∈Set.Iio (orderOf r):=by
    rw [ord];change i < 8;simp [I] at in_;omega
  have ct:R.card=I.card:=Finset.card_image_of_injOn (fun _ h _ k eq=>pow_injOn_Iio_orderOf (low h) (low k) eq)
  have co:Nat.card (Root (p^e))=(Finset.univ.filter (fun x:ZMod (p^e)=>x^4= -1)).card:=by
    rw [Nat.card_eq_fintype_card];exact Fintype.card_subtype _
  rw [co,←set_,ct];decide

theorem prime_power_no_roots {p e:ℕ} (prime:p.Prime) (odd:p≠2) (mod_:p%8≠1) (ep:0<e):
    IsEmpty (Root (p^e)):=by
  letI:NeZero (p^e):=⟨pow_ne_zero _ prime.ne_zero⟩
  refine ⟨fun r=>mod_ (OMA.R_mo_191889_R1.prime_residue (Nat.coprime_one_right r.val.val) prime odd ?_)⟩
  simpa using (dvd_pow_self p ep.ne').trans (val_norm_divides r)

theorem two_power_no_roots {e:ℕ} (ep:2≤e):IsEmpty (Root (2^e)):=by
  letI:NeZero (2^e):=⟨by positivity⟩
  refine ⟨fun r=>OMA.R_mo_191889_R1.not_four (Nat.coprime_one_right r.val.val) ?_⟩
  have h:4∣2^e:=pow_dvd_pow 2 ep
  simpa using h.trans (val_norm_divides r)

#print axioms prime_power_four_roots
#print axioms prime_power_no_roots
#print axioms two_power_no_roots
end PowerfulEuclid.EqualityCase

