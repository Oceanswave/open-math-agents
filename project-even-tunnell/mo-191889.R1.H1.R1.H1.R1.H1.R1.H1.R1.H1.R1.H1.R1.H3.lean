import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Complete modular slope sieve for twenty-three prime-sized boxes. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CongruentFilter

private def squareMask (m w x:ℕ):Bool:=w.testBit (x%m)
private theorem mask_true {m w:ℕ} (hp:0 < m) (cert:∀i:Fin m,w.testBit (i.val*i.val%m)=true)
    (z:ℕ):squareMask m w (z*z)=true:=by
  have h:=cert ⟨z%m,Nat.mod_lt _ hp⟩
  simpa only [squareMask,Nat.mul_mod_mod,Nat.mod_mul_mod] using h

def maybeSquare (x:ℕ):Bool:=
  squareMask 64 0x202021202030213 x && squareMask 63 0x402483012450293 x &&
    squareMask 65 0x1218a019866014613 x && (let w:=x.sqrt;w*w==x)

theorem square_test {x:ℕ}:maybeSquare x=true ↔ IsSquare x:=by
  constructor
  · intro hit
    exact ⟨x.sqrt,(beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2).symm⟩
  · rintro ⟨w,rfl⟩
    have a:=mask_true (w:=0x202021202030213) (show 0<64 by decide) (by decide +kernel) w
    have b:=mask_true (w:=0x402483012450293) (show 0<63 by decide) (by decide +kernel) w
    have c:=mask_true (w:=0x1218a019866014613) (show 0<65 by decide) (by decide +kernel) w
    simp [maybeSquare,a,b,c,Nat.sqrt_eq]

end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter.CoverSieve

inductive Kind | middle | plus | minus deriving DecidableEq, Repr

def poly {R:Type*} [CommRing R] (k:Kind) (a b:R):R:=match k with
  | .middle=>a^4+b^4
  | .plus=>a^4+4*b^4+12*a^2*b^2
  | .minus=>a^4+4*b^4-12*a^2*b^2

theorem homogenize {R:Type*} [CommRing R] (k:Kind) (a b:R):poly k (a*b) b=poly k a 1*b^4:=by
  cases k <;> simp only [poly] <;> ring

theorem cast_poly (p:ℕ) (k:Kind) (r s:ℕ):
    ((poly k (r:ℤ) (s:ℤ):ℤ):ZMod p)=poly k (r:ZMod p) s:=by
  cases k <;> simp [poly]

def isRoot (k:Kind) (p a:ℕ):Bool:=decide (poly k (a:ℤ) 1 % (p:ℤ)=0)
def possible (k:Kind) (p r s:ℕ):Bool:=
  let n:=(poly k (r:ℤ) s).toNat
  decide (0<n) && maybeSquare (n/p)

theorem possible_of_eq {k:Kind} {p r s z:ℕ} (pp:0<p) (zp:0<z)
    (eq:poly k (r:ℤ) s=(p:ℤ)*z^2):possible k p r s=true:=by
  have pn:poly k (r:ℤ) s=(p*z^2:ℕ):=by exact_mod_cast eq
  simp only [possible,pn,Int.toNat_natCast,Nat.mul_div_cancel_left _ pp,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨Nat.mul_pos pp (pow_pos zp _),square_test.mpr ⟨z,by rw [pow_two]⟩⟩

theorem slope_of_eq {k:Kind} {p r s z:ℕ} (pr:p.Prime) (sp:0<s) (sm:s<p) (rm:r<p)
    (eq:poly k (r:ℤ) s=(p:ℤ)*z^2):
    ∃a<p,isRoot k p a=true ∧ r=a*s%p:=by
  letI:Fact p.Prime:=⟨pr⟩
  let S:ZMod p:=s
  have sn:S≠0:=by
    intro h
    have dv:p∣s:=(ZMod.natCast_eq_zero_iff s p).mp h
    exact (not_le_of_gt sm) (Nat.le_of_dvd sp dv)
  let A:ZMod p:=(r:ZMod p)/S
  have express:A*S=(r:ZMod p):=div_mul_cancel₀ _ sn
  have zero:poly k (r:ZMod p) (s:ZMod p)=0:=by
    rw [←cast_poly,eq];simp
  have root:poly k A 1=0:=by
    have h:=homogenize k A S
    rw [express] at h
    exact (mul_eq_zero.mp (h.symm.trans zero)).resolve_right (pow_ne_zero _ sn)
  have root':((poly k (A.val:ℤ) 1:ℤ):ZMod p)=0:=by
    change ((poly k (A.val:ℤ) ((1:ℕ):ℤ):ℤ):ZMod p)=0
    rw [cast_poly,Nat.cast_one,ZMod.natCast_zmod_val,root]
  have d: (p:ℤ)∣poly k (A.val:ℤ) 1:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp root'
  have v:A.val*s%p=r:=by
    have X:((A.val*s:ℕ):ZMod p)=(r:ZMod p):=by rw [Nat.cast_mul,ZMod.natCast_zmod_val];exact express
    exact ((ZMod.natCast_eq_natCast_iff' ..).mp X).trans (Nat.mod_eq_of_lt rm)
  exact ⟨A.val,ZMod.val_lt A,decide_eq_true (Int.emod_eq_zero_of_dvd d),v.symm⟩

def validates (k:Kind) (p:ℕ) (roots:List ℕ):Bool:=
  (List.range p).all (fun a=> !isRoot k p a || roots.contains a) &&
  roots.all (fun a=>(List.range p).all fun s=> !possible k p (a*s%p) s)

theorem ruled_out {p:ℕ} {k:Kind} {roots:List ℕ} (pr:p.Prime) (ok:validates k p roots=true)
    {r s z:ℕ} (sp:0<s) (zp:0<z) (rm:r<p) (sm:s<p):
    poly k (r:ℤ) s≠(p:ℤ)*z^2:=by
  intro eq
  obtain ⟨a,ap,root,coord⟩:=slope_of_eq pr sp sm rm eq
  obtain ⟨all_,no⟩:=Bool.and_eq_true_iff.mp ok
  have inc:=List.all_eq_true.mp all_ a (List.mem_range.mpr ap)
  simp only [root,Bool.not_true,Bool.false_or,List.contains_iff_mem] at inc
  have test:=List.all_eq_true.mp (List.all_eq_true.mp no a inc) s (List.mem_range.mpr sm)
  rw [←coord,possible_of_eq pr.pos zp eq] at test
  contradiction

end PowerfulEuclid.CongruentFilter.CoverSieve
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox1601
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 1601 [310, 408, 1193, 1291]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 1601 [18, 178, 1423, 1583]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 1601 [716, 720, 881, 885]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<1601) (sm:s<1601):
    ¬(((r+s)%2=1 ∧ r^4+s^4=1601*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=1601*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=1601*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 1601:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=1601*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(1601:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=1601*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(1601:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=1601*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=1601*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox1601
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox3889
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 3889 [427, 592, 3297, 3462]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 3889 [111, 1927, 1962, 3778]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 3889 [163, 167, 3722, 3726]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<3889) (sm:s<3889):
    ¬(((r+s)%2=1 ∧ r^4+s^4=3889*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=3889*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=3889*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 3889:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=3889*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(3889:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=3889*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(3889:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=3889*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=3889*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox3889
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4049
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 4049 [665, 755, 3294, 3384]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 4049 [348, 861, 3188, 3701]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 4049 [88, 92, 3957, 3961]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<4049) (sm:s<4049):
    ¬(((r+s)%2=1 ∧ r^4+s^4=4049*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=4049*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=4049*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 4049:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=4049*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(4049:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=4049*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(4049:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=4049*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=4049*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4049
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4801
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 4801 [1484, 1582, 3219, 3317]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 4801 [260, 1071, 3730, 4541]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 4801 [96, 100, 4701, 4705]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<4801) (sm:s<4801):
    ¬(((r+s)%2=1 ∧ r^4+s^4=4801*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=4801*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=4801*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 4801:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=4801*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(4801:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=4801*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(4801:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=4801*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=4801*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4801
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5153
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 5153 [925, 1298, 3855, 4228]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 5153 [81, 827, 4326, 5072]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 5153 [2221, 2225, 2928, 2932]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<5153) (sm:s<5153):
    ¬(((r+s)%2=1 ∧ r^4+s^4=5153*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=5153*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=5153*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 5153:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=5153*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(5153:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=5153*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(5153:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=5153*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=5153*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5153
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 5233 [696, 1812, 3421, 4537]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 5233 [1781, 1998, 3235, 3452]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 5233 [1114, 1118, 4115, 4119]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<5233) (sm:s<5233):
    ¬(((r+s)%2=1 ∧ r^4+s^4=5233*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=5233*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=5233*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 5233:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=5233*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(5233:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=5233*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(5233:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=5233*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=5233*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5233
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5441
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 5441 [896, 1172, 4269, 4545]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 5441 [1531, 2605, 2836, 3910]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 5441 [274, 278, 5163, 5167]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<5441) (sm:s<5441):
    ¬(((r+s)%2=1 ∧ r^4+s^4=5441*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=5441*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=5441*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 5441:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=5441*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(5441:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=5441*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(5441:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=5441*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=5441*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5441
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5569
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 5569 [1010, 2586, 2983, 4559]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 5569 [27, 1650, 3919, 5542]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 5569 [1574, 1578, 3991, 3995]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<5569) (sm:s<5569):
    ¬(((r+s)%2=1 ∧ r^4+s^4=5569*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=5569*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=5569*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 5569:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=5569*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(5569:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=5569*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(5569:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=5569*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=5569*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5569
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5857
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 5857 [102, 1091, 4766, 5755]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 5857 [1427, 2044, 3813, 4430]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 5857 [987, 991, 4866, 4870]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<5857) (sm:s<5857):
    ¬(((r+s)%2=1 ∧ r^4+s^4=5857*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=5857*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=5857*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 5857:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=5857*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(5857:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=5857*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(5857:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=5857*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=5857*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5857
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6337
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 6337 [338, 3131, 3206, 5999]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 6337 [2512, 3113, 3224, 3825]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 6337 [2791, 2795, 3542, 3546]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<6337) (sm:s<6337):
    ¬(((r+s)%2=1 ∧ r^4+s^4=6337*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=6337*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=6337*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 6337:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=6337*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(6337:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=6337*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(6337:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=6337*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=6337*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6337
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6529
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 6529 [1095, 2707, 3822, 5434]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 6529 [820, 1895, 4634, 5709]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 6529 [1610, 1614, 4915, 4919]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<6529) (sm:s<6529):
    ¬(((r+s)%2=1 ∧ r^4+s^4=6529*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=6529*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=6529*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 6529:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=6529*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(6529:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=6529*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(6529:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=6529*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=6529*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6529
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7121
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 7121 [225, 2975, 4146, 6896]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 7121 [1194, 2815, 4306, 5927]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 7121 [3198, 3202, 3919, 3923]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<7121) (sm:s<7121):
    ¬(((r+s)%2=1 ∧ r^4+s^4=7121*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=7121*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=7121*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 7121:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=7121*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(7121:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=7121*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(7121:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=7121*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=7121*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7121
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7841
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 7841 [1479, 2725, 5116, 6362]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 7841 [850, 1642, 6199, 6991]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 7841 [3635, 3639, 4202, 4206]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<7841) (sm:s<7841):
    ¬(((r+s)%2=1 ∧ r^4+s^4=7841*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=7841*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=7841*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 7841:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=7841*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(7841:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=7841*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(7841:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=7841*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=7841*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7841
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8209
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 8209 [1030, 2383, 5826, 7179]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 8209 [465, 918, 7291, 7744]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 8209 [1351, 1355, 6854, 6858]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<8209) (sm:s<8209):
    ¬(((r+s)%2=1 ∧ r^4+s^4=8209*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=8209*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=8209*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 8209:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=8209*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(8209:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=8209*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(8209:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=8209*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=8209*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8209
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8353
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 8353 [190, 1187, 7166, 8163]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 8353 [1600, 3999, 4354, 6753]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 8353 [995, 999, 7354, 7358]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<8353) (sm:s<8353):
    ¬(((r+s)%2=1 ∧ r^4+s^4=8353*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=8353*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=8353*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 8353:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=8353*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(8353:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=8353*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(8353:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=8353*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=8353*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8353
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8369
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 8369 [1692, 2943, 5426, 6677]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 8369 [81, 2583, 5786, 8288]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 8369 [3732, 3736, 4633, 4637]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<8369) (sm:s<8369):
    ¬(((r+s)%2=1 ∧ r^4+s^4=8369*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=8369*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=8369*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 8369:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=8369*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(8369:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=8369*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(8369:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=8369*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=8369*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8369
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8513
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 8513 [156, 382, 8131, 8357]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 8513 [2180, 2632, 5881, 6333]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 8513 [536, 540, 7973, 7977]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<8513) (sm:s<8513):
    ¬(((r+s)%2=1 ∧ r^4+s^4=8513*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=8513*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=8513*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 8513:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=8513*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(8513:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=8513*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(8513:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=8513*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=8513*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8513
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8609
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 8609 [510, 3528, 5081, 8099]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 8609 [378, 911, 7698, 8231]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 8609 [3016, 3020, 5589, 5593]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<8609) (sm:s<8609):
    ¬(((r+s)%2=1 ∧ r^4+s^4=8609*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=8609*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=8609*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 8609:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=8609*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(8609:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=8609*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(8609:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=8609*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=8609*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8609
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8641
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 8641 [2103, 2264, 6377, 6538]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 8641 [3005, 3327, 5314, 5636]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 8641 [4272, 4276, 4365, 4369]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<8641) (sm:s<8641):
    ¬(((r+s)%2=1 ∧ r^4+s^4=8641*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=8641*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=8641*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 8641:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=8641*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(8641:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=8641*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(8641:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=8641*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=8641*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8641
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9137
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 9137 [531, 2409, 6728, 8606]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 9137 [368, 3625, 5512, 8769]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 9137 [1876, 1880, 7257, 7261]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<9137) (sm:s<9137):
    ¬(((r+s)%2=1 ∧ r^4+s^4=9137*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=9137*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=9137*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 9137:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=9137*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(9137:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=9137*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(9137:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=9137*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=9137*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9137
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9473
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 9473 [3423, 4677, 4796, 6050]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 9473 [1090, 3598, 5875, 8383]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 9473 [1371, 1375, 8098, 8102]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<9473) (sm:s<9473):
    ¬(((r+s)%2=1 ∧ r^4+s^4=9473*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=9473*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=9473*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 9473:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=9473*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(9473:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=9473*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(9473:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=9473*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=9473*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9473
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9521
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 9521 [4607, 4745, 4776, 4914]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 9521 [4111, 4449, 5072, 5410]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 9521 [136, 140, 9381, 9385]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<9521) (sm:s<9521):
    ¬(((r+s)%2=1 ∧ r^4+s^4=9521*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=9521*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=9521*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 9521:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=9521*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(9521:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=9521*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(9521:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=9521*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=9521*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9521
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9601
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem middle:validates .middle 9601 [3435, 4405, 5196, 6166]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem plus:validates .plus 9601 [953, 2569, 7032, 8648]=true:=by decide +kernel
set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem minus:validates .minus 9601 [968, 972, 8629, 8633]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<9601) (sm:s<9601):
    ¬(((r+s)%2=1 ∧ r^4+s^4=9601*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=9601*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=9601*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 9601:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=9601*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(9601:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=9601*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(9601:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=9601*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=9601*z^2;linarith only [hz])
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9601
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3:=by
  unfold OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3
  dsimp only
  intro p mem r s z bound sol
  obtain ⟨rp,sp,zp,_,eq⟩:=sol
  have rm:r<p:=lt_of_le_of_lt (le_max_left r s) bound
  have sm:s<p:=lt_of_le_of_lt (le_max_right r s) bound
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox1601.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox3889.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4049.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox4801.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5153.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5233.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5441.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5569.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5857.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6337.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6529.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7121.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7841.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8209.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8353.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8369.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8513.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8609.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox8641.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9137.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9473.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9521.excludes rp sp zp rm sm eq
  · exact PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9601.excludes rp sp zp rm sm eq
