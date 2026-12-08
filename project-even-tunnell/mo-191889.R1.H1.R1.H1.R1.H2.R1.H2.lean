import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H2_R1
/-! The complementary small-product range on the ordered quartic covers is empty. The square tests include every divisor of 2b and every pair of positive parameters with product up to 256. Credit: @Oceanswave. -/
namespace VerifiedDenominator2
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
private theorem cb697:denominatorClear 697 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1241:denominatorClear 1241 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb1649:denominatorClear 1649 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3281:denominatorClear 3281 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3961:denominatorClear 3961 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb3977:denominatorClear 3977 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb5321:denominatorClear 5321 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6001:denominatorClear 6001 256=true:=by decide +kernel
private theorem group0:∀b∈([697,1241,1649,3281,3961,3977,5321,6001]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cb697
  · exact cb1241
  · exact cb1649
  · exact cb3281
  · exact cb3961
  · exact cb3977
  · exact cb5321
  · exact cb6001
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb6953:denominatorClear 6953 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb7913:denominatorClear 7913 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8249:denominatorClear 8249 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb8857:denominatorClear 8857 256=true:=by decide +kernel
set_option maxRecDepth 140000 in
set_option maxHeartbeats 4000000 in
private theorem cb9673:denominatorClear 9673 256=true:=by decide +kernel
private theorem group1:∀b∈([6953,7913,8249,8857,9673]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact cb6953
  · exact cb7913
  · exact cb8249
  · exact cb8857
  · exact cb9673
set_option maxRecDepth 45000 in
private theorem checked:∀b∈([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  have eq:([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ)=([[697,1241,1649,3281,3961,3977,5321,6001],[6953,7913,8249,8857,9673]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq] at hm
  obtain ⟨g,known,inside⟩:=List.mem_flatten.mp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl
  · exact group0 b inside
  · exact group1 b inside
private theorem pos:∀b∈([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ),0<b:=by decide +kernel

end VerifiedDenominator2
open VerifiedDenominator2
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
