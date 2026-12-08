import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1
/-! A prime divisor of a squarefree coefficient divides one of the four parameter factors. At heights up to the largest prime this forces two explicit lines. The complete signed list has 251 coefficients. All finite searches are kernel decisions. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CongruentFilter
def quartic (u v:ℕ):ℕ:=2*u*v*(v-u)*(v+u)
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter

theorem prime_forces_quartic {p b Q:ℕ} (prime:p.Prime) (sf:Squarefree b) (div:p∣b)
    (sq:IsSquare (b*Q)):p∣Q:=by
  obtain ⟨w,e⟩:=sq
  have first:p∣w:=by
    rcases prime.dvd_mul.mp (e ▸ (dvd_mul_of_dvd_left div Q)) with h|h <;> exact h
  obtain ⟨a,rfl⟩:=div
  obtain ⟨t,rfl⟩:=first
  have neq:¬p∣a:=fun d=>Nat.squarefree_iff_prime_squarefree.mp sf p prime (mul_dvd_mul_left p d)
  have eq:p*(a*Q)=p*(p*(t*t)):=by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e
  have cancel:=Nat.mul_left_cancel (n:=p) prime.pos eq
  exact (prime.dvd_mul.mp (cancel ▸ dvd_mul_right p (t*t))).resolve_left neq

theorem small_parameter_lines {p b u v:ℕ} (prime:p.Prime) (odd:2<p) (sf:Squarefree b)
    (div:p∣b) (up:0<u) (lt:u<v) (small:v≤p) (sq:IsSquare (b*quartic u v)):
    v=p ∨ u+v=p:=by
  by_cases eq:v=p
  · exact Or.inl eq
  right
  have vp:v<p:=lt_of_le_of_ne small eq
  have d:=prime_forces_quartic prime sf div sq
  unfold quartic at d
  rcases prime.dvd_mul.mp d with d|d
  · rcases prime.dvd_mul.mp d with d|d
    · rcases prime.dvd_mul.mp d with d|d
      · rcases prime.dvd_mul.mp d with d|d
        · have h:=Nat.le_of_dvd (show 0<2 by decide) d;omega
        · have h:=Nat.le_of_dvd up d;omega
      · have h:=Nat.le_of_dvd (up.trans lt) d;omega
    · have h:=Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d;omega
  · obtain ⟨k,e⟩:=d
    have high:v+u < 2*p:=by omega
    have low:0<v+u:=by omega
    have one:k=1:=by
      by_contra! ne
      by_cases zk:k=0
      · simp [zk] at e;omega
      · have h:=Nat.mul_le_mul_left p (show 2≤k by omega)
        omega
    simp [one] at e;omega

end PowerfulEuclid.CongruentFilter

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

def lineTest (b p u:ℕ):Bool:=!maybeSquare (b*quartic u p) &&
    (2*u≥p || !maybeSquare (b*quartic u (p-u)) )

def clearLines (b p:ℕ):Bool:=(List.range (p-1)).all (fun k=>lineTest b p (k+1))

theorem clear_lines_bound {p b u v:ℕ} (prime:p.Prime) (odd:2<p) (sf:Squarefree b)
    (div:p∣b) (up:0<u) (lt:u<v) (sq:IsSquare (b*quartic u v)) (checked:clearLines b p=true):p<v:=by
  by_contra! small
  have line:=List.all_eq_true.mp checked (u-1) (List.mem_range.mpr (by omega))
  have e:u-1+1=u:=by omega
  rw [e] at line
  obtain ⟨a,d⟩:=Bool.and_eq_true_iff.mp line
  have hit:=square_test.mpr sq
  rcases small_parameter_lines prime odd sf div up lt small sq with h|h
  · subst v;change (!maybeSquare (b*quartic u p))=true at a;simp [hit] at a
  · have vi:p-u=v:=by omega
    change (decide (2*u≥p) || !maybeSquare (b*quartic u (p-u)))=true at d
    rw [vi,hit] at d
    have less:¬2*u≥p:=by omega
    simp [less] at d

end PowerfulEuclid.CongruentFilter

namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine41:clearLines 41 41=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine73:clearLines 73 73=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine89:clearLines 89 89=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine137:clearLines 137 137=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine233:clearLines 233 233=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine241:clearLines 241 241=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine281:clearLines 281 281=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine313:clearLines 313 313=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine353:clearLines 353 353=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine401:clearLines 401 401=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group00:∀bp∈([(41,41),(73,73),(89,89),(137,137),(233,233),(241,241),(281,281),(313,313),(353,353),(401,401)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine41
  · exact checkedLine73
  · exact checkedLine89
  · exact checkedLine137
  · exact checkedLine233
  · exact checkedLine241
  · exact checkedLine281
  · exact checkedLine313
  · exact checkedLine353
  · exact checkedLine401
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine409:clearLines 409 409=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine449:clearLines 449 449=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine457:clearLines 457 457=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine521:clearLines 521 521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine569:clearLines 569 569=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine601:clearLines 601 601=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine617:clearLines 617 617=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine697:clearLines 697 41=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine761:clearLines 761 761=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine769:clearLines 769 769=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group01:∀bp∈([(409,409),(449,449),(457,457),(521,521),(569,569),(601,601),(617,617),(697,41),(761,761),(769,769)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine409
  · exact checkedLine449
  · exact checkedLine457
  · exact checkedLine521
  · exact checkedLine569
  · exact checkedLine601
  · exact checkedLine617
  · exact checkedLine697
  · exact checkedLine761
  · exact checkedLine769
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine809:clearLines 809 809=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine857:clearLines 857 857=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine937:clearLines 937 937=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine953:clearLines 953 953=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine977:clearLines 977 977=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1009:clearLines 1009 1009=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1033:clearLines 1033 1033=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1049:clearLines 1049 1049=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1097:clearLines 1097 1097=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1129:clearLines 1129 1129=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group02:∀bp∈([(809,809),(857,857),(937,937),(953,953),(977,977),(1009,1009),(1033,1033),(1049,1049),(1097,1097),(1129,1129)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine809
  · exact checkedLine857
  · exact checkedLine937
  · exact checkedLine953
  · exact checkedLine977
  · exact checkedLine1009
  · exact checkedLine1033
  · exact checkedLine1049
  · exact checkedLine1097
  · exact checkedLine1129
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1193:clearLines 1193 1193=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1201:clearLines 1201 1201=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1241:clearLines 1241 73=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1249:clearLines 1249 1249=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1289:clearLines 1289 1289=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1321:clearLines 1321 1321=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1361:clearLines 1361 1361=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1433:clearLines 1433 1433=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1481:clearLines 1481 1481=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1489:clearLines 1489 1489=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group03:∀bp∈([(1193,1193),(1201,1201),(1241,73),(1249,1249),(1289,1289),(1321,1321),(1361,1361),(1433,1433),(1481,1481),(1489,1489)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine1193
  · exact checkedLine1201
  · exact checkedLine1241
  · exact checkedLine1249
  · exact checkedLine1289
  · exact checkedLine1321
  · exact checkedLine1361
  · exact checkedLine1433
  · exact checkedLine1481
  · exact checkedLine1489
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1553:clearLines 1553 1553=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1601:clearLines 1601 1601=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1609:clearLines 1609 1609=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1649:clearLines 1649 97=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1657:clearLines 1657 1657=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1697:clearLines 1697 1697=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1721:clearLines 1721 1721=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1753:clearLines 1753 1753=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1801:clearLines 1801 1801=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1913:clearLines 1913 1913=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group04:∀bp∈([(1553,1553),(1601,1601),(1609,1609),(1649,97),(1657,1657),(1697,1697),(1721,1721),(1753,1753),(1801,1801),(1913,1913)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine1553
  · exact checkedLine1601
  · exact checkedLine1609
  · exact checkedLine1649
  · exact checkedLine1657
  · exact checkedLine1697
  · exact checkedLine1721
  · exact checkedLine1753
  · exact checkedLine1801
  · exact checkedLine1913
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine1993:clearLines 1993 1993=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2017:clearLines 2017 2017=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2081:clearLines 2081 2081=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2089:clearLines 2089 2089=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2113:clearLines 2113 2113=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2137:clearLines 2137 2137=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2153:clearLines 2153 2153=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2161:clearLines 2161 2161=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2273:clearLines 2273 2273=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2281:clearLines 2281 2281=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group05:∀bp∈([(1993,1993),(2017,2017),(2081,2081),(2089,2089),(2113,2113),(2137,2137),(2153,2153),(2161,2161),(2273,2273),(2281,2281)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine1993
  · exact checkedLine2017
  · exact checkedLine2081
  · exact checkedLine2089
  · exact checkedLine2113
  · exact checkedLine2137
  · exact checkedLine2153
  · exact checkedLine2161
  · exact checkedLine2273
  · exact checkedLine2281
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2297:clearLines 2297 2297=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2377:clearLines 2377 2377=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2393:clearLines 2393 2393=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2441:clearLines 2441 2441=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2473:clearLines 2473 2473=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2521:clearLines 2521 2521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2593:clearLines 2593 2593=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2609:clearLines 2609 2609=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2617:clearLines 2617 2617=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2633:clearLines 2633 2633=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group06:∀bp∈([(2297,2297),(2377,2377),(2393,2393),(2441,2441),(2473,2473),(2521,2521),(2593,2593),(2609,2609),(2617,2617),(2633,2633)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine2297
  · exact checkedLine2377
  · exact checkedLine2393
  · exact checkedLine2441
  · exact checkedLine2473
  · exact checkedLine2521
  · exact checkedLine2593
  · exact checkedLine2609
  · exact checkedLine2617
  · exact checkedLine2633
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2689:clearLines 2689 2689=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2713:clearLines 2713 2713=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2729:clearLines 2729 2729=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2777:clearLines 2777 2777=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2857:clearLines 2857 2857=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2953:clearLines 2953 2953=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine2969:clearLines 2969 2969=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3001:clearLines 3001 3001=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3041:clearLines 3041 3041=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3049:clearLines 3049 3049=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group07:∀bp∈([(2689,2689),(2713,2713),(2729,2729),(2777,2777),(2857,2857),(2953,2953),(2969,2969),(3001,3001),(3041,3041),(3049,3049)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine2689
  · exact checkedLine2713
  · exact checkedLine2729
  · exact checkedLine2777
  · exact checkedLine2857
  · exact checkedLine2953
  · exact checkedLine2969
  · exact checkedLine3001
  · exact checkedLine3041
  · exact checkedLine3049
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3089:clearLines 3089 3089=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3169:clearLines 3169 3169=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3209:clearLines 3209 3209=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3217:clearLines 3217 3217=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3257:clearLines 3257 3257=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3281:clearLines 3281 193=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3313:clearLines 3313 3313=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3361:clearLines 3361 3361=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3433:clearLines 3433 3433=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3449:clearLines 3449 3449=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group08:∀bp∈([(3089,3089),(3169,3169),(3209,3209),(3217,3217),(3257,3257),(3281,193),(3313,3313),(3361,3361),(3433,3433),(3449,3449)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine3089
  · exact checkedLine3169
  · exact checkedLine3209
  · exact checkedLine3217
  · exact checkedLine3257
  · exact checkedLine3281
  · exact checkedLine3313
  · exact checkedLine3361
  · exact checkedLine3433
  · exact checkedLine3449
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3529:clearLines 3529 3529=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3593:clearLines 3593 3593=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3617:clearLines 3617 3617=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3673:clearLines 3673 3673=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3761:clearLines 3761 3761=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3769:clearLines 3769 3769=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3793:clearLines 3793 3793=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3833:clearLines 3833 3833=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3881:clearLines 3881 3881=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3889:clearLines 3889 3889=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group09:∀bp∈([(3529,3529),(3593,3593),(3617,3617),(3673,3673),(3761,3761),(3769,3769),(3793,3793),(3833,3833),(3881,3881),(3889,3889)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine3529
  · exact checkedLine3593
  · exact checkedLine3617
  · exact checkedLine3673
  · exact checkedLine3761
  · exact checkedLine3769
  · exact checkedLine3793
  · exact checkedLine3833
  · exact checkedLine3881
  · exact checkedLine3889
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3929:clearLines 3929 3929=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3961:clearLines 3961 233=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine3977:clearLines 3977 97=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4049:clearLines 4049 4049=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4057:clearLines 4057 4057=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4073:clearLines 4073 4073=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4153:clearLines 4153 4153=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4201:clearLines 4201 4201=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4217:clearLines 4217 4217=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4241:clearLines 4241 4241=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group10:∀bp∈([(3929,3929),(3961,233),(3977,97),(4049,4049),(4057,4057),(4073,4073),(4153,4153),(4201,4201),(4217,4217),(4241,4241)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine3929
  · exact checkedLine3961
  · exact checkedLine3977
  · exact checkedLine4049
  · exact checkedLine4057
  · exact checkedLine4073
  · exact checkedLine4153
  · exact checkedLine4201
  · exact checkedLine4217
  · exact checkedLine4241
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4273:clearLines 4273 4273=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4297:clearLines 4297 4297=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4337:clearLines 4337 4337=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4409:clearLines 4409 4409=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4441:clearLines 4441 4441=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4457:clearLines 4457 4457=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4513:clearLines 4513 4513=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4649:clearLines 4649 4649=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4657:clearLines 4657 4657=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4673:clearLines 4673 4673=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group11:∀bp∈([(4273,4273),(4297,4297),(4337,4337),(4409,4409),(4441,4441),(4457,4457),(4513,4513),(4649,4649),(4657,4657),(4673,4673)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine4273
  · exact checkedLine4297
  · exact checkedLine4337
  · exact checkedLine4409
  · exact checkedLine4441
  · exact checkedLine4457
  · exact checkedLine4513
  · exact checkedLine4649
  · exact checkedLine4657
  · exact checkedLine4673
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4729:clearLines 4729 4729=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4793:clearLines 4793 4793=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4801:clearLines 4801 4801=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4889:clearLines 4889 4889=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4937:clearLines 4937 4937=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine4969:clearLines 4969 4969=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5009:clearLines 5009 5009=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5081:clearLines 5081 5081=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5113:clearLines 5113 5113=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5153:clearLines 5153 5153=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group12:∀bp∈([(4729,4729),(4793,4793),(4801,4801),(4889,4889),(4937,4937),(4969,4969),(5009,5009),(5081,5081),(5113,5113),(5153,5153)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine4729
  · exact checkedLine4793
  · exact checkedLine4801
  · exact checkedLine4889
  · exact checkedLine4937
  · exact checkedLine4969
  · exact checkedLine5009
  · exact checkedLine5081
  · exact checkedLine5113
  · exact checkedLine5153
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5209:clearLines 5209 5209=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5233:clearLines 5233 5233=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5273:clearLines 5273 5273=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5297:clearLines 5297 5297=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5321:clearLines 5321 313=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5393:clearLines 5393 5393=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5417:clearLines 5417 5417=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5441:clearLines 5441 5441=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5449:clearLines 5449 5449=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5521:clearLines 5521 5521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group13:∀bp∈([(5209,5209),(5233,5233),(5273,5273),(5297,5297),(5321,313),(5393,5393),(5417,5417),(5441,5441),(5449,5449),(5521,5521)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine5209
  · exact checkedLine5233
  · exact checkedLine5273
  · exact checkedLine5297
  · exact checkedLine5321
  · exact checkedLine5393
  · exact checkedLine5417
  · exact checkedLine5441
  · exact checkedLine5449
  · exact checkedLine5521
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5569:clearLines 5569 5569=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5641:clearLines 5641 5641=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5657:clearLines 5657 5657=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5689:clearLines 5689 5689=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5737:clearLines 5737 5737=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5801:clearLines 5801 5801=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5849:clearLines 5849 5849=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5857:clearLines 5857 5857=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5881:clearLines 5881 5881=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5897:clearLines 5897 5897=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group14:∀bp∈([(5569,5569),(5641,5641),(5657,5657),(5689,5689),(5737,5737),(5801,5801),(5849,5849),(5857,5857),(5881,5881),(5897,5897)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine5569
  · exact checkedLine5641
  · exact checkedLine5657
  · exact checkedLine5689
  · exact checkedLine5737
  · exact checkedLine5801
  · exact checkedLine5849
  · exact checkedLine5857
  · exact checkedLine5881
  · exact checkedLine5897
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine5953:clearLines 5953 5953=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6001:clearLines 6001 353=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6073:clearLines 6073 6073=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6089:clearLines 6089 6089=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6113:clearLines 6113 6113=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6121:clearLines 6121 6121=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6217:clearLines 6217 6217=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6257:clearLines 6257 6257=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6329:clearLines 6329 6329=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6337:clearLines 6337 6337=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group15:∀bp∈([(5953,5953),(6001,353),(6073,6073),(6089,6089),(6113,6113),(6121,6121),(6217,6217),(6257,6257),(6329,6329),(6337,6337)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine5953
  · exact checkedLine6001
  · exact checkedLine6073
  · exact checkedLine6089
  · exact checkedLine6113
  · exact checkedLine6121
  · exact checkedLine6217
  · exact checkedLine6257
  · exact checkedLine6329
  · exact checkedLine6337
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6361:clearLines 6361 6361=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6473:clearLines 6473 6473=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6521:clearLines 6521 6521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6529:clearLines 6529 6529=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6553:clearLines 6553 6553=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6569:clearLines 6569 6569=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6689:clearLines 6689 6689=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6737:clearLines 6737 6737=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6761:clearLines 6761 6761=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6793:clearLines 6793 6793=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group16:∀bp∈([(6361,6361),(6473,6473),(6521,6521),(6529,6529),(6553,6553),(6569,6569),(6689,6689),(6737,6737),(6761,6761),(6793,6793)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine6361
  · exact checkedLine6473
  · exact checkedLine6521
  · exact checkedLine6529
  · exact checkedLine6553
  · exact checkedLine6569
  · exact checkedLine6689
  · exact checkedLine6737
  · exact checkedLine6761
  · exact checkedLine6793
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6833:clearLines 6833 6833=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6841:clearLines 6841 6841=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6857:clearLines 6857 6857=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6953:clearLines 6953 409=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6961:clearLines 6961 6961=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine6977:clearLines 6977 6977=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7001:clearLines 7001 7001=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7121:clearLines 7121 7121=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7129:clearLines 7129 7129=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7177:clearLines 7177 7177=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group17:∀bp∈([(6833,6833),(6841,6841),(6857,6857),(6953,409),(6961,6961),(6977,6977),(7001,7001),(7121,7121),(7129,7129),(7177,7177)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine6833
  · exact checkedLine6841
  · exact checkedLine6857
  · exact checkedLine6953
  · exact checkedLine6961
  · exact checkedLine6977
  · exact checkedLine7001
  · exact checkedLine7121
  · exact checkedLine7129
  · exact checkedLine7177
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7193:clearLines 7193 7193=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7297:clearLines 7297 7297=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7321:clearLines 7321 7321=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7369:clearLines 7369 7369=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7393:clearLines 7393 7393=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7417:clearLines 7417 7417=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7433:clearLines 7433 7433=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7457:clearLines 7457 7457=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7481:clearLines 7481 7481=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7529:clearLines 7529 7529=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group18:∀bp∈([(7193,7193),(7297,7297),(7321,7321),(7369,7369),(7393,7393),(7417,7417),(7433,7433),(7457,7457),(7481,7481),(7529,7529)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine7193
  · exact checkedLine7297
  · exact checkedLine7321
  · exact checkedLine7369
  · exact checkedLine7393
  · exact checkedLine7417
  · exact checkedLine7433
  · exact checkedLine7457
  · exact checkedLine7481
  · exact checkedLine7529
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7561:clearLines 7561 7561=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7577:clearLines 7577 7577=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7649:clearLines 7649 7649=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7673:clearLines 7673 7673=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7681:clearLines 7681 7681=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7753:clearLines 7753 7753=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7793:clearLines 7793 7793=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7817:clearLines 7817 7817=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7841:clearLines 7841 7841=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7873:clearLines 7873 7873=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group19:∀bp∈([(7561,7561),(7577,7577),(7649,7649),(7673,7673),(7681,7681),(7753,7753),(7793,7793),(7817,7817),(7841,7841),(7873,7873)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine7561
  · exact checkedLine7577
  · exact checkedLine7649
  · exact checkedLine7673
  · exact checkedLine7681
  · exact checkedLine7753
  · exact checkedLine7793
  · exact checkedLine7817
  · exact checkedLine7841
  · exact checkedLine7873
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7913:clearLines 7913 193=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7937:clearLines 7937 7937=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine7993:clearLines 7993 7993=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8009:clearLines 8009 8009=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8089:clearLines 8089 8089=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8161:clearLines 8161 8161=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8209:clearLines 8209 8209=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8233:clearLines 8233 8233=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8249:clearLines 8249 113=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8273:clearLines 8273 8273=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group20:∀bp∈([(7913,193),(7937,7937),(7993,7993),(8009,8009),(8089,8089),(8161,8161),(8209,8209),(8233,8233),(8249,113),(8273,8273)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine7913
  · exact checkedLine7937
  · exact checkedLine7993
  · exact checkedLine8009
  · exact checkedLine8089
  · exact checkedLine8161
  · exact checkedLine8209
  · exact checkedLine8233
  · exact checkedLine8249
  · exact checkedLine8273
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8297:clearLines 8297 8297=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8329:clearLines 8329 8329=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8353:clearLines 8353 8353=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8369:clearLines 8369 8369=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8377:clearLines 8377 8377=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8513:clearLines 8513 8513=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8521:clearLines 8521 8521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8537:clearLines 8537 8537=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8609:clearLines 8609 8609=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8641:clearLines 8641 8641=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group21:∀bp∈([(8297,8297),(8329,8329),(8353,8353),(8369,8369),(8377,8377),(8513,8513),(8521,8521),(8537,8537),(8609,8609),(8641,8641)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine8297
  · exact checkedLine8329
  · exact checkedLine8353
  · exact checkedLine8369
  · exact checkedLine8377
  · exact checkedLine8513
  · exact checkedLine8521
  · exact checkedLine8537
  · exact checkedLine8609
  · exact checkedLine8641
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8681:clearLines 8681 8681=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8689:clearLines 8689 8689=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8713:clearLines 8713 8713=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8761:clearLines 8761 8761=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8849:clearLines 8849 8849=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8857:clearLines 8857 521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8929:clearLines 8929 8929=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine8969:clearLines 8969 8969=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9001:clearLines 9001 9001=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9041:clearLines 9041 9041=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group22:∀bp∈([(8681,8681),(8689,8689),(8713,8713),(8761,8761),(8849,8849),(8857,521),(8929,8929),(8969,8969),(9001,9001),(9041,9041)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine8681
  · exact checkedLine8689
  · exact checkedLine8713
  · exact checkedLine8761
  · exact checkedLine8849
  · exact checkedLine8857
  · exact checkedLine8929
  · exact checkedLine8969
  · exact checkedLine9001
  · exact checkedLine9041
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9049:clearLines 9049 9049=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9137:clearLines 9137 9137=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9161:clearLines 9161 9161=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9209:clearLines 9209 9209=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9241:clearLines 9241 9241=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9257:clearLines 9257 9257=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9337:clearLines 9337 9337=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9377:clearLines 9377 9377=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9433:clearLines 9433 9433=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9473:clearLines 9473 9473=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group23:∀bp∈([(9049,9049),(9137,9137),(9161,9161),(9209,9209),(9241,9241),(9257,9257),(9337,9337),(9377,9377),(9433,9433),(9473,9473)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine9049
  · exact checkedLine9137
  · exact checkedLine9161
  · exact checkedLine9209
  · exact checkedLine9241
  · exact checkedLine9257
  · exact checkedLine9337
  · exact checkedLine9377
  · exact checkedLine9433
  · exact checkedLine9473
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9497:clearLines 9497 9497=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9521:clearLines 9521 9521=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9601:clearLines 9601 9601=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9673:clearLines 9673 569=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9689:clearLines 9689 9689=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9697:clearLines 9697 9697=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9721:clearLines 9721 9721=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9769:clearLines 9769 9769=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9817:clearLines 9817 9817=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9833:clearLines 9833 9833=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group24:∀bp∈([(9497,9497),(9521,9521),(9601,9601),(9673,569),(9689,9689),(9697,9697),(9721,9721),(9769,9769),(9817,9817),(9833,9833)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine9497
  · exact checkedLine9521
  · exact checkedLine9601
  · exact checkedLine9673
  · exact checkedLine9689
  · exact checkedLine9697
  · exact checkedLine9721
  · exact checkedLine9769
  · exact checkedLine9817
  · exact checkedLine9833
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem checkedLine9929:clearLines 9929 9929=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem group25:∀bp∈([(9929,9929)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact checkedLine9929
end PowerfulEuclid.CongruentFilter
namespace PowerfulEuclid.CongruentFilter

def heightCases:List (ℕ×ℕ):=[(41,41),(73,73),(89,89),(137,137),(233,233),(241,241),(281,281),(313,313),(353,353),(401,401),(409,409),(449,449),(457,457),(521,521),(569,569),(601,601),(617,617),(697,41),(761,761),(769,769),(809,809),(857,857),(937,937),(953,953),(977,977),(1009,1009),(1033,1033),(1049,1049),(1097,1097),(1129,1129),(1193,1193),(1201,1201),(1241,73),(1249,1249),(1289,1289),(1321,1321),(1361,1361),(1433,1433),(1481,1481),(1489,1489),(1553,1553),(1601,1601),(1609,1609),(1649,97),(1657,1657),(1697,1697),(1721,1721),(1753,1753),(1801,1801),(1913,1913),(1993,1993),(2017,2017),(2081,2081),(2089,2089),(2113,2113),(2137,2137),(2153,2153),(2161,2161),(2273,2273),(2281,2281),(2297,2297),(2377,2377),(2393,2393),(2441,2441),(2473,2473),(2521,2521),(2593,2593),(2609,2609),(2617,2617),(2633,2633),(2689,2689),(2713,2713),(2729,2729),(2777,2777),(2857,2857),(2953,2953),(2969,2969),(3001,3001),(3041,3041),(3049,3049),(3089,3089),(3169,3169),(3209,3209),(3217,3217),(3257,3257),(3281,193),(3313,3313),(3361,3361),(3433,3433),(3449,3449),(3529,3529),(3593,3593),(3617,3617),(3673,3673),(3761,3761),(3769,3769),(3793,3793),(3833,3833),(3881,3881),(3889,3889),(3929,3929),(3961,233),(3977,97),(4049,4049),(4057,4057),(4073,4073),(4153,4153),(4201,4201),(4217,4217),(4241,4241),(4273,4273),(4297,4297),(4337,4337),(4409,4409),(4441,4441),(4457,4457),(4513,4513),(4649,4649),(4657,4657),(4673,4673),(4729,4729),(4793,4793),(4801,4801),(4889,4889),(4937,4937),(4969,4969),(5009,5009),(5081,5081),(5113,5113),(5153,5153),(5209,5209),(5233,5233),(5273,5273),(5297,5297),(5321,313),(5393,5393),(5417,5417),(5441,5441),(5449,5449),(5521,5521),(5569,5569),(5641,5641),(5657,5657),(5689,5689),(5737,5737),(5801,5801),(5849,5849),(5857,5857),(5881,5881),(5897,5897),(5953,5953),(6001,353),(6073,6073),(6089,6089),(6113,6113),(6121,6121),(6217,6217),(6257,6257),(6329,6329),(6337,6337),(6361,6361),(6473,6473),(6521,6521),(6529,6529),(6553,6553),(6569,6569),(6689,6689),(6737,6737),(6761,6761),(6793,6793),(6833,6833),(6841,6841),(6857,6857),(6953,409),(6961,6961),(6977,6977),(7001,7001),(7121,7121),(7129,7129),(7177,7177),(7193,7193),(7297,7297),(7321,7321),(7369,7369),(7393,7393),(7417,7417),(7433,7433),(7457,7457),(7481,7481),(7529,7529),(7561,7561),(7577,7577),(7649,7649),(7673,7673),(7681,7681),(7753,7753),(7793,7793),(7817,7817),(7841,7841),(7873,7873),(7913,193),(7937,7937),(7993,7993),(8009,8009),(8089,8089),(8161,8161),(8209,8209),(8233,8233),(8249,113),(8273,8273),(8297,8297),(8329,8329),(8353,8353),(8369,8369),(8377,8377),(8513,8513),(8521,8521),(8537,8537),(8609,8609),(8641,8641),(8681,8681),(8689,8689),(8713,8713),(8761,8761),(8849,8849),(8857,521),(8929,8929),(8969,8969),(9001,9001),(9041,9041),(9049,9049),(9137,9137),(9161,9161),(9209,9209),(9241,9241),(9257,9257),(9337,9337),(9377,9377),(9433,9433),(9473,9473),(9497,9497),(9521,9521),(9601,9601),(9673,569),(9689,9689),(9697,9697),(9721,9721),(9769,9769),(9817,9817),(9833,9833),(9929,9929)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem height_checks:∀bp∈heightCases,clearLines bp.1 bp.2=true:=by
  intro bp hb
  have e:heightCases=([[(41,41),(73,73),(89,89),(137,137),(233,233),(241,241),(281,281),(313,313),(353,353),(401,401)],[(409,409),(449,449),(457,457),(521,521),(569,569),(601,601),(617,617),(697,41),(761,761),(769,769)],[(809,809),(857,857),(937,937),(953,953),(977,977),(1009,1009),(1033,1033),(1049,1049),(1097,1097),(1129,1129)],[(1193,1193),(1201,1201),(1241,73),(1249,1249),(1289,1289),(1321,1321),(1361,1361),(1433,1433),(1481,1481),(1489,1489)],[(1553,1553),(1601,1601),(1609,1609),(1649,97),(1657,1657),(1697,1697),(1721,1721),(1753,1753),(1801,1801),(1913,1913)],[(1993,1993),(2017,2017),(2081,2081),(2089,2089),(2113,2113),(2137,2137),(2153,2153),(2161,2161),(2273,2273),(2281,2281)],[(2297,2297),(2377,2377),(2393,2393),(2441,2441),(2473,2473),(2521,2521),(2593,2593),(2609,2609),(2617,2617),(2633,2633)],[(2689,2689),(2713,2713),(2729,2729),(2777,2777),(2857,2857),(2953,2953),(2969,2969),(3001,3001),(3041,3041),(3049,3049)],[(3089,3089),(3169,3169),(3209,3209),(3217,3217),(3257,3257),(3281,193),(3313,3313),(3361,3361),(3433,3433),(3449,3449)],[(3529,3529),(3593,3593),(3617,3617),(3673,3673),(3761,3761),(3769,3769),(3793,3793),(3833,3833),(3881,3881),(3889,3889)],[(3929,3929),(3961,233),(3977,97),(4049,4049),(4057,4057),(4073,4073),(4153,4153),(4201,4201),(4217,4217),(4241,4241)],[(4273,4273),(4297,4297),(4337,4337),(4409,4409),(4441,4441),(4457,4457),(4513,4513),(4649,4649),(4657,4657),(4673,4673)],[(4729,4729),(4793,4793),(4801,4801),(4889,4889),(4937,4937),(4969,4969),(5009,5009),(5081,5081),(5113,5113),(5153,5153)],[(5209,5209),(5233,5233),(5273,5273),(5297,5297),(5321,313),(5393,5393),(5417,5417),(5441,5441),(5449,5449),(5521,5521)],[(5569,5569),(5641,5641),(5657,5657),(5689,5689),(5737,5737),(5801,5801),(5849,5849),(5857,5857),(5881,5881),(5897,5897)],[(5953,5953),(6001,353),(6073,6073),(6089,6089),(6113,6113),(6121,6121),(6217,6217),(6257,6257),(6329,6329),(6337,6337)],[(6361,6361),(6473,6473),(6521,6521),(6529,6529),(6553,6553),(6569,6569),(6689,6689),(6737,6737),(6761,6761),(6793,6793)],[(6833,6833),(6841,6841),(6857,6857),(6953,409),(6961,6961),(6977,6977),(7001,7001),(7121,7121),(7129,7129),(7177,7177)],[(7193,7193),(7297,7297),(7321,7321),(7369,7369),(7393,7393),(7417,7417),(7433,7433),(7457,7457),(7481,7481),(7529,7529)],[(7561,7561),(7577,7577),(7649,7649),(7673,7673),(7681,7681),(7753,7753),(7793,7793),(7817,7817),(7841,7841),(7873,7873)],[(7913,193),(7937,7937),(7993,7993),(8009,8009),(8089,8089),(8161,8161),(8209,8209),(8233,8233),(8249,113),(8273,8273)],[(8297,8297),(8329,8329),(8353,8353),(8369,8369),(8377,8377),(8513,8513),(8521,8521),(8537,8537),(8609,8609),(8641,8641)],[(8681,8681),(8689,8689),(8713,8713),(8761,8761),(8849,8849),(8857,521),(8929,8929),(8969,8969),(9001,9001),(9041,9041)],[(9049,9049),(9137,9137),(9161,9161),(9209,9209),(9241,9241),(9257,9257),(9337,9337),(9377,9377),(9433,9433),(9473,9473)],[(9497,9497),(9521,9521),(9601,9601),(9673,569),(9689,9689),(9697,9697),(9721,9721),(9769,9769),(9817,9817),(9833,9833)],[(9929,9929)]]:List (List (ℕ×ℕ))).flatten:=by decide +kernel
  rw [e] at hb
  obtain ⟨row,known,inside⟩:=List.mem_flatten.mp hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group00 bp inside
  · exact group01 bp inside
  · exact group02 bp inside
  · exact group03 bp inside
  · exact group04 bp inside
  · exact group05 bp inside
  · exact group06 bp inside
  · exact group07 bp inside
  · exact group08 bp inside
  · exact group09 bp inside
  · exact group10 bp inside
  · exact group11 bp inside
  · exact group12 bp inside
  · exact group13 bp inside
  · exact group14 bp inside
  · exact group15 bp inside
  · exact group16 bp inside
  · exact group17 bp inside
  · exact group18 bp inside
  · exact group19 bp inside
  · exact group20 bp inside
  · exact group21 bp inside
  · exact group22 bp inside
  · exact group23 bp inside
  · exact group24 bp inside
  · exact group25 bp inside

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem row_primes:∀bp∈heightCases,2 ≤ bp.2 ∧ bp.2.minFac=bp.2 ∧ 2<bp.2 ∧ bp.2∣bp.1 ∧ Squarefree bp.1:=by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem ordered_height_cases:∀bp∈(([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ).map (fun b=>(b,b)) ++ ([(697,41),(1241,73),(1649,97),(3281,193),(3961,233),(3977,97),(5321,313),(6001,353),(6953,409),(7913,193),(8249,113),(8857,521),(9673,569)]:List (ℕ×ℕ))),bp∈heightCases:=by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem all_height_bounds:∀bp∈heightCases,∀u v:ℕ,0<u → u<v →
    IsSquare (bp.1*quartic u v) → bp.2<v:=by
  intro bp hb u v up uv sq
  obtain ⟨two,prime,odd,div,sf⟩:=row_primes bp hb
  exact clear_lines_bound (Nat.prime_def_minFac.mpr ⟨two,prime⟩) odd sf div up uv sq (height_checks bp hb)

end PowerfulEuclid.CongruentFilter
open PowerfulEuclid.CongruentFilter
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R1.H3 := by
  intro bp bm u v up uv small sq
  exact (all_height_bounds bp (ordered_height_cases bp bm) u v up uv sq).not_ge small
