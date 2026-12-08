import SlidingFourBudget
namespace MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour.Period
set_option maxRecDepth 25000
set_option maxHeartbeats 50000000
def length:ℕ:=464
def word:ℕ:=188873133940071028271975802295077439950972766561223183818696851593772594732431773919680688508334855007479176329045522364124
def repeated:ℕ→ℕ
  | 0=>0
  | m+1=>2^length*repeated m+word
def tripleCount (i:ℕ):ℕ:=((List.range length).filter fun j=>decide (((word*2^length+word)>>>j)%8=i)).length

theorem uniform_three:∀ i:Fin 8,tripleCount i=58:=by decide +kernel
theorem row_bounds:(mat length word).a+(mat length word).b≤2^231 ∧
    (mat length word).c+(mat length word).d≤2^231:=by decide +kernel
theorem bounded_rows (m:ℕ):
    (ds (length*m) (repeated m)).1≤(2^231)^m ∧ (ds (length*m) (repeated m)).2≤(2^231)^m:=by
  induction m with
  | zero=>decide +kernel
  | succ m ih=>
    rw [Nat.mul_succ,repeated,at_block length (length*m) (repeated m) word (by decide +kernel)]
    let mat_:=mat length word
    have hk:=row_bounds
    let v:=ds (length*m) (repeated m)
    have row (a b:ℕ) (cap:a+b≤2^231):a*v.1+b*v.2≤(2^231)^(m+1):=by
      calc
        _ ≤ a*(2^231)^m+b*(2^231)^m:=Nat.add_le_add (Nat.mul_le_mul_left _ ih.1) (Nat.mul_le_mul_left _ ih.2)
        _ = (a+b)*(2^231)^m:=(Nat.add_mul ..).symm
        _ ≤ (2^231)*(2^231)^m:=Nat.mul_le_mul_right _ cap
        _ = (2^231)^(m+1):=(pow_succ' (2^231:ℕ) m).symm
    exact ⟨row _ _ hk.1,row _ _ hk.2⟩

theorem periodic_area (m:ℕ):area (length*m) (repeated m)≤2^(462*m):=by
  obtain ⟨a,b⟩:=bounded_rows m
  apply (Nat.mul_le_mul a b).trans_eq
  rw [←pow_add,←pow_mul]
  congr 1
  omega

#print axioms uniform_three
#print axioms periodic_area
end MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour.Period
