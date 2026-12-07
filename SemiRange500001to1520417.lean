import SemiRule500001x17
import SemiRule500001x41
import SemiRule500001x73
import SemiRule500001x89
import SemiRule500001x97
import SemiRule500001x113
import SemiRule500001x137
import SemiRule500001x193
import SemiRule500001x233
import SemiRule500001x241
import SemiRule500001x257
import SemiRule500001x281
import SemiRule500001x313
import SemiRule500001x337
import SemiRule500001x353
import SemiRule500001x401
import SemiRule500001x409
import SemiRule500001x433
import SemiRule500001x449
import SemiRule500001x457
import SemiRule500001x521
import SemiRule500001x569
import SemiRule500001x577
import SemiRule500001x593
import SemiRule500001x601
import SemiRule500001x617
import SemiRule500001x641
import SemiRule500001x673
import SemiRule500001x761
import SemiRule500001x769
import SemiRule500001x809
import SemiRule500001x857
import SemiRule500001x881
import SemiRule500001x929
import SemiRule500001x937
import SemiRule500001x953
import SemiRule500001x977
import SemiRule500001x1009
import SemiRule500001x1033
import SemiRule500001x1049
import SemiRule500001x1097
import SemiRule500001x1129
import SemiRule500001x1153
import SemiRule500001x1193
import SemiRule500001x1201
import SemiRule500001x1217
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def factors : Array ℕ:=#[0,3,0,5,3,0,7,3,5,0,3,0,0,3,0,11,3,0,5,3,7,13,3,5,0,3,11,7,3,0,0,3,0,5,3,0,17,3,5,0,3,7,0,3,0,19,3,13,5,3,0,0,3,5,0,3,0,0,3,11,13,3,7,5,3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3,0,11,3,5,0,3,13,17,3,23,7,3,11,5,3,0,0,3,5,13,3,0,19,3,7,29,3,0,5,3,0,7,3,5,11,3,0,0,3,0,31,3,0,5,3,7,0,3,5,0,3,0,7,3,29,23,3,0,5,3,19,0,3,5,0,3,7,11,3,0,0,3,0,5,3]
private def primes : List ℕ:=([17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457,521,569,577,593,601,617,641,673,761,769,809,857,881,929,937,953,977,1009,1033,1049,1097,1129,1153,1193,1201,1217] : List ℕ)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem tableGood : ∀ i : Fin 155, let z:=8*i.val+1; let w:=factors[i.val]!; z∈primes ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem semiRange500001 {p q : ℕ} (pp : p.Prime) (pm : p%8=1) (qp : q.Prime) (qm : q%8=1) (lt : p<q) (mod : (p*q)%16=1) (lo : 500001≤p*q) (hi : p*q<1520417) : SquareGoal (p*q) := by
  have cap : p<1234 := by
    by_contra! large
    have v:=Nat.mul_le_mul large (large.trans lt.le)
    omega
  let i : Fin 155:=⟨p/8,by omega⟩
  have eq : 8*i.val+1=p:=by dsimp [i];omega
  have h:=tableGood i
  dsimp only at h
  rw [eq] at h
  have mem : p∈([17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457,521,569,577,593,601,617,641,673,761,769,809,857,881,929,937,953,977,1009,1033,1049,1097,1129,1153,1193,1201,1217] : List ℕ) := by
    rcases h with h|one|⟨lo,hi,dv⟩
    · exact h
    · exact (pp.ne_one one).elim
    · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact semiRule500001x17 qp qm lt mod lo hi
  · exact semiRule500001x41 qp qm lt mod lo hi
  · exact semiRule500001x73 qp qm lt mod lo hi
  · exact semiRule500001x89 qp qm lt mod lo hi
  · exact semiRule500001x97 qp qm lt mod lo hi
  · exact semiRule500001x113 qp qm lt mod lo hi
  · exact semiRule500001x137 qp qm lt mod lo hi
  · exact semiRule500001x193 qp qm lt mod lo hi
  · exact semiRule500001x233 qp qm lt mod lo hi
  · exact semiRule500001x241 qp qm lt mod lo hi
  · exact semiRule500001x257 qp qm lt mod lo hi
  · exact semiRule500001x281 qp qm lt mod lo hi
  · exact semiRule500001x313 qp qm lt mod lo hi
  · exact semiRule500001x337 qp qm lt mod lo hi
  · exact semiRule500001x353 qp qm lt mod lo hi
  · exact semiRule500001x401 qp qm lt mod lo hi
  · exact semiRule500001x409 qp qm lt mod lo hi
  · exact semiRule500001x433 qp qm lt mod lo hi
  · exact semiRule500001x449 qp qm lt mod lo hi
  · exact semiRule500001x457 qp qm lt mod lo hi
  · exact semiRule500001x521 qp qm lt mod lo hi
  · exact semiRule500001x569 qp qm lt mod lo hi
  · exact semiRule500001x577 qp qm lt mod lo hi
  · exact semiRule500001x593 qp qm lt mod lo hi
  · exact semiRule500001x601 qp qm lt mod lo hi
  · exact semiRule500001x617 qp qm lt mod lo hi
  · exact semiRule500001x641 qp qm lt mod lo hi
  · exact semiRule500001x673 qp qm lt mod lo hi
  · exact semiRule500001x761 qp qm lt mod lo hi
  · exact semiRule500001x769 qp qm lt mod lo hi
  · exact semiRule500001x809 qp qm lt mod lo hi
  · exact semiRule500001x857 qp qm lt mod lo hi
  · exact semiRule500001x881 qp qm lt mod lo hi
  · exact semiRule500001x929 qp qm lt mod lo hi
  · exact semiRule500001x937 qp qm lt mod lo hi
  · exact semiRule500001x953 qp qm lt mod lo hi
  · exact semiRule500001x977 qp qm lt mod lo hi
  · exact semiRule500001x1009 qp qm lt mod lo hi
  · exact semiRule500001x1033 qp qm lt mod lo hi
  · exact semiRule500001x1049 qp qm lt mod lo hi
  · exact semiRule500001x1097 qp qm lt mod lo hi
  · exact semiRule500001x1129 qp qm lt mod lo hi
  · exact semiRule500001x1153 qp qm lt mod lo hi
  · exact semiRule500001x1193 qp qm lt mod lo hi
  · exact semiRule500001x1201 qp qm lt mod lo hi
  · exact semiRule500001x1217 qp qm lt mod lo hi
end PowerfulEuclid.Cube.Primitive
