import SemiRule250001x17
import SemiRule250001x41
import SemiRule250001x73
import SemiRule250001x89
import SemiRule250001x97
import SemiRule250001x113
import SemiRule250001x137
import SemiRule250001x193
import SemiRule250001x233
import SemiRule250001x241
import SemiRule250001x257
import SemiRule250001x281
import SemiRule250001x313
import SemiRule250001x337
import SemiRule250001x353
import SemiRule250001x401
import SemiRule250001x409
import SemiRule250001x433
import SemiRule250001x449
import SemiRule250001x457
import SemiRule250001x521
import SemiRule250001x569
import SemiRule250001x577
import SemiRule250001x593
import SemiRule250001x601
import SemiRule250001x617
import SemiRule250001x641
import SemiRule250001x673
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def factors : Array ℕ:=#[0,3,0,5,3,0,7,3,5,0,3,0,0,3,0,11,3,0,5,3,7,13,3,5,0,3,11,7,3,0,0,3,0,5,3,0,17,3,5,0,3,7,0,3,0,19,3,13,5,3,0,0,3,5,0,3,0,0,3,11,13,3,7,5,3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3,0,11,3,5,0,3,13,17,3]
private def primes : List ℕ:=([17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457,521,569,577,593,601,617,641,673] : List ℕ)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem tableGood : ∀ i : Fin 89, let z:=8*i.val+1; let w:=factors[i.val]!; z∈primes ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem semiRange250001 {p q : ℕ} (pp : p.Prime) (pm : p%8=1) (qp : q.Prime) (qm : q%8=1) (lt : p<q) (mod : (p*q)%16=1) (lo : 250001≤p*q) (hi : p*q<500001) : SquareGoal (p*q) := by
  have cap : p<708 := by
    by_contra! large
    have v:=Nat.mul_le_mul large (large.trans lt.le)
    omega
  let i : Fin 89:=⟨p/8,by omega⟩
  have eq : 8*i.val+1=p:=by dsimp [i];omega
  have h:=tableGood i
  dsimp only at h
  rw [eq] at h
  have mem : p∈([17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457,521,569,577,593,601,617,641,673] : List ℕ) := by
    rcases h with h|one|⟨lo,hi,dv⟩
    · exact h
    · exact (pp.ne_one one).elim
    · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact semiRule250001x17 qp qm lt mod lo hi
  · exact semiRule250001x41 qp qm lt mod lo hi
  · exact semiRule250001x73 qp qm lt mod lo hi
  · exact semiRule250001x89 qp qm lt mod lo hi
  · exact semiRule250001x97 qp qm lt mod lo hi
  · exact semiRule250001x113 qp qm lt mod lo hi
  · exact semiRule250001x137 qp qm lt mod lo hi
  · exact semiRule250001x193 qp qm lt mod lo hi
  · exact semiRule250001x233 qp qm lt mod lo hi
  · exact semiRule250001x241 qp qm lt mod lo hi
  · exact semiRule250001x257 qp qm lt mod lo hi
  · exact semiRule250001x281 qp qm lt mod lo hi
  · exact semiRule250001x313 qp qm lt mod lo hi
  · exact semiRule250001x337 qp qm lt mod lo hi
  · exact semiRule250001x353 qp qm lt mod lo hi
  · exact semiRule250001x401 qp qm lt mod lo hi
  · exact semiRule250001x409 qp qm lt mod lo hi
  · exact semiRule250001x433 qp qm lt mod lo hi
  · exact semiRule250001x449 qp qm lt mod lo hi
  · exact semiRule250001x457 qp qm lt mod lo hi
  · exact semiRule250001x521 qp qm lt mod lo hi
  · exact semiRule250001x569 qp qm lt mod lo hi
  · exact semiRule250001x577 qp qm lt mod lo hi
  · exact semiRule250001x593 qp qm lt mod lo hi
  · exact semiRule250001x601 qp qm lt mod lo hi
  · exact semiRule250001x617 qp qm lt mod lo hi
  · exact semiRule250001x641 qp qm lt mod lo hi
  · exact semiRule250001x673 qp qm lt mod lo hi
end PowerfulEuclid.Cube.Primitive
