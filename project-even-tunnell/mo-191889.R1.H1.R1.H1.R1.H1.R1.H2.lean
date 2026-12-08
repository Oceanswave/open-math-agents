import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H1_R1
/-! The complementary small-product range on the ordered quartic covers is empty. The square tests include every divisor of 2b and every pair of positive parameters with product up to 256. Credit: @Oceanswave. -/
namespace VerifiedDenominator1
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
def outerValue (e f r s:ℕ):ℕ:=
  let A:=e*r^2
  let B:=f*s^2
  (A+B)^2+4*A*B

def coverPairsClear (e f K:ℕ):Bool:=(List.range K).all fun i=>
  let r:=i+1
  (List.range (K/r)).all fun j=> !maybeSquare (outerValue e f r (j+1))

theorem clear_pairs_sound {e f K r s:ℕ} (rp:0<r) (sp:0<s) (rs:r*s≤K)
    (ok:coverPairsClear e f K=true):¬IsSquare (outerValue e f r s):=by
  have rk:r≤K:=le_trans (by simpa using Nat.mul_le_mul_left r sp : r≤r*s) rs
  have first:=List.all_eq_true.mp ok (r-1) (List.mem_range.mpr (by omega))
  simp only [show r-1+1=r by omega] at first
  have sk:s≤K/r:=(Nat.le_div_iff_mul_le rp).mpr (by simpa only [mul_comm] using rs)
  have step:=List.all_eq_true.mp first (s-1) (List.mem_range.mpr (by omega))
  simp only [show s-1+1=s by omega] at step
  exact fun sq=>by simpa [square_test.mpr sq] using step

def coverDivisors (b:ℕ):List ℕ:=((List.range (2*b)).map (·+1)).filter (·∣2*b)

theorem cover_divisors_mem {e f b:ℕ} (bp:0<b) (eq:e*f=2*b):e∈coverDivisors b:=by
  have d:e∣2*b:=⟨f,eq.symm⟩
  have en:e≠0:=by rintro rfl;simp at eq;omega
  have small:=Nat.le_of_dvd (show 0<2*b by positivity) d
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true d⟩

def denominatorClear (b K:ℕ):Bool:=(coverDivisors b).all fun e=>coverPairsClear e (2*b/e) K
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb41:denominatorClear 41 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb73:denominatorClear 73 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb89:denominatorClear 89 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb137:denominatorClear 137 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb233:denominatorClear 233 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb241:denominatorClear 241 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb281:denominatorClear 281 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb313:denominatorClear 313 256=true:=by decide +kernel
private theorem group0:∀b∈([41,73,89,137,233,241,281,313]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb41
  · exact cb73
  · exact cb89
  · exact cb137
  · exact cb233
  · exact cb241
  · exact cb281
  · exact cb313
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb353:denominatorClear 353 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb401:denominatorClear 401 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb409:denominatorClear 409 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb449:denominatorClear 449 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb457:denominatorClear 457 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb521:denominatorClear 521 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb569:denominatorClear 569 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb601:denominatorClear 601 256=true:=by decide +kernel
private theorem group1:∀b∈([353,401,409,449,457,521,569,601]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb353
  · exact cb401
  · exact cb409
  · exact cb449
  · exact cb457
  · exact cb521
  · exact cb569
  · exact cb601
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb617:denominatorClear 617 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb761:denominatorClear 761 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb769:denominatorClear 769 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb809:denominatorClear 809 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb857:denominatorClear 857 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb937:denominatorClear 937 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb953:denominatorClear 953 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb977:denominatorClear 977 256=true:=by decide +kernel
private theorem group2:∀b∈([617,761,769,809,857,937,953,977]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb617
  · exact cb761
  · exact cb769
  · exact cb809
  · exact cb857
  · exact cb937
  · exact cb953
  · exact cb977
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1009:denominatorClear 1009 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1033:denominatorClear 1033 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1049:denominatorClear 1049 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1097:denominatorClear 1097 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1129:denominatorClear 1129 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1193:denominatorClear 1193 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1201:denominatorClear 1201 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1249:denominatorClear 1249 256=true:=by decide +kernel
private theorem group3:∀b∈([1009,1033,1049,1097,1129,1193,1201,1249]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb1009
  · exact cb1033
  · exact cb1049
  · exact cb1097
  · exact cb1129
  · exact cb1193
  · exact cb1201
  · exact cb1249
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1289:denominatorClear 1289 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1321:denominatorClear 1321 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1361:denominatorClear 1361 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1433:denominatorClear 1433 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1481:denominatorClear 1481 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1489:denominatorClear 1489 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1553:denominatorClear 1553 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1601:denominatorClear 1601 256=true:=by decide +kernel
private theorem group4:∀b∈([1289,1321,1361,1433,1481,1489,1553,1601]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb1289
  · exact cb1321
  · exact cb1361
  · exact cb1433
  · exact cb1481
  · exact cb1489
  · exact cb1553
  · exact cb1601
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1609:denominatorClear 1609 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1657:denominatorClear 1657 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1697:denominatorClear 1697 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1721:denominatorClear 1721 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1753:denominatorClear 1753 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1801:denominatorClear 1801 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1913:denominatorClear 1913 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1993:denominatorClear 1993 256=true:=by decide +kernel
private theorem group5:∀b∈([1609,1657,1697,1721,1753,1801,1913,1993]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb1609
  · exact cb1657
  · exact cb1697
  · exact cb1721
  · exact cb1753
  · exact cb1801
  · exact cb1913
  · exact cb1993
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2017:denominatorClear 2017 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2081:denominatorClear 2081 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2089:denominatorClear 2089 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2113:denominatorClear 2113 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2137:denominatorClear 2137 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2153:denominatorClear 2153 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2161:denominatorClear 2161 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2273:denominatorClear 2273 256=true:=by decide +kernel
private theorem group6:∀b∈([2017,2081,2089,2113,2137,2153,2161,2273]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb2017
  · exact cb2081
  · exact cb2089
  · exact cb2113
  · exact cb2137
  · exact cb2153
  · exact cb2161
  · exact cb2273
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2281:denominatorClear 2281 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2297:denominatorClear 2297 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2377:denominatorClear 2377 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2393:denominatorClear 2393 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2441:denominatorClear 2441 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2473:denominatorClear 2473 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2521:denominatorClear 2521 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2593:denominatorClear 2593 256=true:=by decide +kernel
private theorem group7:∀b∈([2281,2297,2377,2393,2441,2473,2521,2593]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb2281
  · exact cb2297
  · exact cb2377
  · exact cb2393
  · exact cb2441
  · exact cb2473
  · exact cb2521
  · exact cb2593
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2609:denominatorClear 2609 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2617:denominatorClear 2617 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2633:denominatorClear 2633 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2689:denominatorClear 2689 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2713:denominatorClear 2713 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2729:denominatorClear 2729 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2777:denominatorClear 2777 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2857:denominatorClear 2857 256=true:=by decide +kernel
private theorem group8:∀b∈([2609,2617,2633,2689,2713,2729,2777,2857]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb2609
  · exact cb2617
  · exact cb2633
  · exact cb2689
  · exact cb2713
  · exact cb2729
  · exact cb2777
  · exact cb2857
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2953:denominatorClear 2953 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb2969:denominatorClear 2969 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3001:denominatorClear 3001 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3041:denominatorClear 3041 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3049:denominatorClear 3049 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3089:denominatorClear 3089 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3169:denominatorClear 3169 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3209:denominatorClear 3209 256=true:=by decide +kernel
private theorem group9:∀b∈([2953,2969,3001,3041,3049,3089,3169,3209]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb2953
  · exact cb2969
  · exact cb3001
  · exact cb3041
  · exact cb3049
  · exact cb3089
  · exact cb3169
  · exact cb3209
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3217:denominatorClear 3217 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3257:denominatorClear 3257 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3313:denominatorClear 3313 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3361:denominatorClear 3361 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3433:denominatorClear 3433 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3449:denominatorClear 3449 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3529:denominatorClear 3529 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3593:denominatorClear 3593 256=true:=by decide +kernel
private theorem group10:∀b∈([3217,3257,3313,3361,3433,3449,3529,3593]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb3217
  · exact cb3257
  · exact cb3313
  · exact cb3361
  · exact cb3433
  · exact cb3449
  · exact cb3529
  · exact cb3593
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3617:denominatorClear 3617 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3673:denominatorClear 3673 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3761:denominatorClear 3761 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3769:denominatorClear 3769 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3793:denominatorClear 3793 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3833:denominatorClear 3833 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3881:denominatorClear 3881 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3889:denominatorClear 3889 256=true:=by decide +kernel
private theorem group11:∀b∈([3617,3673,3761,3769,3793,3833,3881,3889]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb3617
  · exact cb3673
  · exact cb3761
  · exact cb3769
  · exact cb3793
  · exact cb3833
  · exact cb3881
  · exact cb3889
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3929:denominatorClear 3929 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4049:denominatorClear 4049 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4057:denominatorClear 4057 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4073:denominatorClear 4073 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4153:denominatorClear 4153 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4201:denominatorClear 4201 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4217:denominatorClear 4217 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4241:denominatorClear 4241 256=true:=by decide +kernel
private theorem group12:∀b∈([3929,4049,4057,4073,4153,4201,4217,4241]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb3929
  · exact cb4049
  · exact cb4057
  · exact cb4073
  · exact cb4153
  · exact cb4201
  · exact cb4217
  · exact cb4241
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4273:denominatorClear 4273 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4297:denominatorClear 4297 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4337:denominatorClear 4337 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4409:denominatorClear 4409 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4441:denominatorClear 4441 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4457:denominatorClear 4457 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4513:denominatorClear 4513 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4649:denominatorClear 4649 256=true:=by decide +kernel
private theorem group13:∀b∈([4273,4297,4337,4409,4441,4457,4513,4649]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb4273
  · exact cb4297
  · exact cb4337
  · exact cb4409
  · exact cb4441
  · exact cb4457
  · exact cb4513
  · exact cb4649
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4657:denominatorClear 4657 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4673:denominatorClear 4673 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4729:denominatorClear 4729 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4793:denominatorClear 4793 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4801:denominatorClear 4801 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4889:denominatorClear 4889 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4937:denominatorClear 4937 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb4969:denominatorClear 4969 256=true:=by decide +kernel
private theorem group14:∀b∈([4657,4673,4729,4793,4801,4889,4937,4969]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb4657
  · exact cb4673
  · exact cb4729
  · exact cb4793
  · exact cb4801
  · exact cb4889
  · exact cb4937
  · exact cb4969
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5009:denominatorClear 5009 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5081:denominatorClear 5081 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5113:denominatorClear 5113 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5153:denominatorClear 5153 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5209:denominatorClear 5209 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5233:denominatorClear 5233 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5273:denominatorClear 5273 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5297:denominatorClear 5297 256=true:=by decide +kernel
private theorem group15:∀b∈([5009,5081,5113,5153,5209,5233,5273,5297]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb5009
  · exact cb5081
  · exact cb5113
  · exact cb5153
  · exact cb5209
  · exact cb5233
  · exact cb5273
  · exact cb5297
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5393:denominatorClear 5393 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5417:denominatorClear 5417 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5441:denominatorClear 5441 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5449:denominatorClear 5449 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5521:denominatorClear 5521 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5569:denominatorClear 5569 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5641:denominatorClear 5641 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5657:denominatorClear 5657 256=true:=by decide +kernel
private theorem group16:∀b∈([5393,5417,5441,5449,5521,5569,5641,5657]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb5393
  · exact cb5417
  · exact cb5441
  · exact cb5449
  · exact cb5521
  · exact cb5569
  · exact cb5641
  · exact cb5657
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5689:denominatorClear 5689 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5737:denominatorClear 5737 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5801:denominatorClear 5801 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5849:denominatorClear 5849 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5857:denominatorClear 5857 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5881:denominatorClear 5881 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5897:denominatorClear 5897 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5953:denominatorClear 5953 256=true:=by decide +kernel
private theorem group17:∀b∈([5689,5737,5801,5849,5857,5881,5897,5953]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb5689
  · exact cb5737
  · exact cb5801
  · exact cb5849
  · exact cb5857
  · exact cb5881
  · exact cb5897
  · exact cb5953
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6073:denominatorClear 6073 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6089:denominatorClear 6089 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6113:denominatorClear 6113 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6121:denominatorClear 6121 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6217:denominatorClear 6217 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6257:denominatorClear 6257 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6329:denominatorClear 6329 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6337:denominatorClear 6337 256=true:=by decide +kernel
private theorem group18:∀b∈([6073,6089,6113,6121,6217,6257,6329,6337]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb6073
  · exact cb6089
  · exact cb6113
  · exact cb6121
  · exact cb6217
  · exact cb6257
  · exact cb6329
  · exact cb6337
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6361:denominatorClear 6361 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6473:denominatorClear 6473 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6521:denominatorClear 6521 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6529:denominatorClear 6529 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6553:denominatorClear 6553 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6569:denominatorClear 6569 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6689:denominatorClear 6689 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6737:denominatorClear 6737 256=true:=by decide +kernel
private theorem group19:∀b∈([6361,6473,6521,6529,6553,6569,6689,6737]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb6361
  · exact cb6473
  · exact cb6521
  · exact cb6529
  · exact cb6553
  · exact cb6569
  · exact cb6689
  · exact cb6737
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6761:denominatorClear 6761 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6793:denominatorClear 6793 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6833:denominatorClear 6833 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6841:denominatorClear 6841 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6857:denominatorClear 6857 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6961:denominatorClear 6961 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6977:denominatorClear 6977 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7001:denominatorClear 7001 256=true:=by decide +kernel
private theorem group20:∀b∈([6761,6793,6833,6841,6857,6961,6977,7001]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb6761
  · exact cb6793
  · exact cb6833
  · exact cb6841
  · exact cb6857
  · exact cb6961
  · exact cb6977
  · exact cb7001
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7121:denominatorClear 7121 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7129:denominatorClear 7129 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7177:denominatorClear 7177 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7193:denominatorClear 7193 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7297:denominatorClear 7297 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7321:denominatorClear 7321 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7369:denominatorClear 7369 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7393:denominatorClear 7393 256=true:=by decide +kernel
private theorem group21:∀b∈([7121,7129,7177,7193,7297,7321,7369,7393]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb7121
  · exact cb7129
  · exact cb7177
  · exact cb7193
  · exact cb7297
  · exact cb7321
  · exact cb7369
  · exact cb7393
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7417:denominatorClear 7417 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7433:denominatorClear 7433 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7457:denominatorClear 7457 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7481:denominatorClear 7481 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7529:denominatorClear 7529 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7561:denominatorClear 7561 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7577:denominatorClear 7577 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7649:denominatorClear 7649 256=true:=by decide +kernel
private theorem group22:∀b∈([7417,7433,7457,7481,7529,7561,7577,7649]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb7417
  · exact cb7433
  · exact cb7457
  · exact cb7481
  · exact cb7529
  · exact cb7561
  · exact cb7577
  · exact cb7649
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7673:denominatorClear 7673 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7681:denominatorClear 7681 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7753:denominatorClear 7753 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7793:denominatorClear 7793 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7817:denominatorClear 7817 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7841:denominatorClear 7841 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7873:denominatorClear 7873 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7937:denominatorClear 7937 256=true:=by decide +kernel
private theorem group23:∀b∈([7673,7681,7753,7793,7817,7841,7873,7937]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb7673
  · exact cb7681
  · exact cb7753
  · exact cb7793
  · exact cb7817
  · exact cb7841
  · exact cb7873
  · exact cb7937
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7993:denominatorClear 7993 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8009:denominatorClear 8009 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8089:denominatorClear 8089 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8161:denominatorClear 8161 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8209:denominatorClear 8209 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8233:denominatorClear 8233 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8273:denominatorClear 8273 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8297:denominatorClear 8297 256=true:=by decide +kernel
private theorem group24:∀b∈([7993,8009,8089,8161,8209,8233,8273,8297]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb7993
  · exact cb8009
  · exact cb8089
  · exact cb8161
  · exact cb8209
  · exact cb8233
  · exact cb8273
  · exact cb8297
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8329:denominatorClear 8329 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8353:denominatorClear 8353 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8369:denominatorClear 8369 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8377:denominatorClear 8377 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8513:denominatorClear 8513 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8521:denominatorClear 8521 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8537:denominatorClear 8537 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8609:denominatorClear 8609 256=true:=by decide +kernel
private theorem group25:∀b∈([8329,8353,8369,8377,8513,8521,8537,8609]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb8329
  · exact cb8353
  · exact cb8369
  · exact cb8377
  · exact cb8513
  · exact cb8521
  · exact cb8537
  · exact cb8609
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8641:denominatorClear 8641 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8681:denominatorClear 8681 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8689:denominatorClear 8689 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8713:denominatorClear 8713 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8761:denominatorClear 8761 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8849:denominatorClear 8849 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8929:denominatorClear 8929 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8969:denominatorClear 8969 256=true:=by decide +kernel
private theorem group26:∀b∈([8641,8681,8689,8713,8761,8849,8929,8969]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb8641
  · exact cb8681
  · exact cb8689
  · exact cb8713
  · exact cb8761
  · exact cb8849
  · exact cb8929
  · exact cb8969
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9001:denominatorClear 9001 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9041:denominatorClear 9041 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9049:denominatorClear 9049 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9137:denominatorClear 9137 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9161:denominatorClear 9161 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9209:denominatorClear 9209 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9241:denominatorClear 9241 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9257:denominatorClear 9257 256=true:=by decide +kernel
private theorem group27:∀b∈([9001,9041,9049,9137,9161,9209,9241,9257]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb9001
  · exact cb9041
  · exact cb9049
  · exact cb9137
  · exact cb9161
  · exact cb9209
  · exact cb9241
  · exact cb9257
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9337:denominatorClear 9337 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9377:denominatorClear 9377 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9433:denominatorClear 9433 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9473:denominatorClear 9473 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9497:denominatorClear 9497 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9521:denominatorClear 9521 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9601:denominatorClear 9601 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9689:denominatorClear 9689 256=true:=by decide +kernel
private theorem group28:∀b∈([9337,9377,9433,9473,9497,9521,9601,9689]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb9337
  · exact cb9377
  · exact cb9433
  · exact cb9473
  · exact cb9497
  · exact cb9521
  · exact cb9601
  · exact cb9689
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9697:denominatorClear 9697 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9721:denominatorClear 9721 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9769:denominatorClear 9769 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9817:denominatorClear 9817 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9833:denominatorClear 9833 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9929:denominatorClear 9929 256=true:=by decide +kernel
private theorem group29:∀b∈([9697,9721,9769,9817,9833,9929]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb9697
  · exact cb9721
  · exact cb9769
  · exact cb9817
  · exact cb9833
  · exact cb9929
set_option maxRecDepth 45000 in
private theorem checked:∀b∈([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  have eq:([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ)=([[41,73,89,137,233,241,281,313],[353,401,409,449,457,521,569,601],[617,761,769,809,857,937,953,977],[1009,1033,1049,1097,1129,1193,1201,1249],[1289,1321,1361,1433,1481,1489,1553,1601],[1609,1657,1697,1721,1753,1801,1913,1993],[2017,2081,2089,2113,2137,2153,2161,2273],[2281,2297,2377,2393,2441,2473,2521,2593],[2609,2617,2633,2689,2713,2729,2777,2857],[2953,2969,3001,3041,3049,3089,3169,3209],[3217,3257,3313,3361,3433,3449,3529,3593],[3617,3673,3761,3769,3793,3833,3881,3889],[3929,4049,4057,4073,4153,4201,4217,4241],[4273,4297,4337,4409,4441,4457,4513,4649],[4657,4673,4729,4793,4801,4889,4937,4969],[5009,5081,5113,5153,5209,5233,5273,5297],[5393,5417,5441,5449,5521,5569,5641,5657],[5689,5737,5801,5849,5857,5881,5897,5953],[6073,6089,6113,6121,6217,6257,6329,6337],[6361,6473,6521,6529,6553,6569,6689,6737],[6761,6793,6833,6841,6857,6961,6977,7001],[7121,7129,7177,7193,7297,7321,7369,7393],[7417,7433,7457,7481,7529,7561,7577,7649],[7673,7681,7753,7793,7817,7841,7873,7937],[7993,8009,8089,8161,8209,8233,8273,8297],[8329,8353,8369,8377,8513,8521,8537,8609],[8641,8681,8689,8713,8761,8849,8929,8969],[9001,9041,9049,9137,9161,9209,9241,9257],[9337,9377,9433,9473,9497,9521,9601,9689],[9697,9721,9769,9817,9833,9929]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq] at hm
  obtain ⟨g,known,inside⟩:=List.mem_flatten.mp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group0 b inside
  · exact group1 b inside
  · exact group2 b inside
  · exact group3 b inside
  · exact group4 b inside
  · exact group5 b inside
  · exact group6 b inside
  · exact group7 b inside
  · exact group8 b inside
  · exact group9 b inside
  · exact group10 b inside
  · exact group11 b inside
  · exact group12 b inside
  · exact group13 b inside
  · exact group14 b inside
  · exact group15 b inside
  · exact group16 b inside
  · exact group17 b inside
  · exact group18 b inside
  · exact group19 b inside
  · exact group20 b inside
  · exact group21 b inside
  · exact group22 b inside
  · exact group23 b inside
  · exact group24 b inside
  · exact group25 b inside
  · exact group26 b inside
  · exact group27 b inside
  · exact group28 b inside
  · exact group29 b inside
private theorem pos:∀b∈([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ),0<b:=by decide +kernel

end VerifiedDenominator1
open VerifiedDenominator1
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro b hm e f r s ef _ rp sp small sq
  have bp:=pos b hm
  have ep:0<e:=by
    by_contra! h
    have zero:e=0:=by omega
    rw [zero,zero_mul] at ef;omega
  have ok:=List.all_eq_true.mp (checked b hm) e (cover_divisors_mem bp ef)
  change coverPairsClear e (2*b/e) 256=true at ok
  rw [←ef,Nat.mul_div_cancel_left _ ep] at ok
  exact clear_pairs_sound rp sp small ok sq
