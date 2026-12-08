import RecurrentFiveShears
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth

def flatUnit (n j:ℕ):ℕ:=if 5≤n ∧ (j%32=0 ∨ j%32=31) then 1 else 0
def flatCount:ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,j=>flatCount n (j/2)+flatUnit (n+1) j

theorem flatCount_le (n j:ℕ):flatCount n j≤n:=by
  induction n generalizing j with
  | zero=>simp [flatCount]
  | succ n ih=>have a:=ih (j/2);unfold flatCount flatUnit;split <;> omega

theorem same_run_succ (bit:Bool) (r:ℕ) (rs:List ℕ):
    index bit ((r+1)::rs)/2=index bit (r::rs):=by
  have p:0<2^r:=Nat.two_pow_pos _
  cases bit <;> simp only [index,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq,if_false,if_true,pow_succ,Nat.add_zero,←Nat.mul_assoc] <;> omega

theorem flat_of_run (bit:Bool) (r:ℕ) (rs:List ℕ):
    flatCount rs.sum (index (!bit) rs)+(r-4)≤flatCount ((r::rs).sum) (index bit (r::rs)):=by
  induction r with
  | zero=>cases bit <;> simp [index]
  | succ r ih=>
    rw [List.sum_cons,Nat.succ_add,flatCount,same_run_succ]
    simp only [List.sum_cons] at ih
    by_cases h:5≤r+1
    · have alternatives:=five_suffix bit (r+1) rs h
      dsimp only at alternatives
      rcases alternatives with L|R
      all_goals
        have p:index bit ((r+1)::rs)%32=0 ∨ index bit ((r+1)::rs)%32=31:=by omega
        rw [flatUnit,if_pos ⟨by omega,p⟩];omega
    · omega

theorem long_le_flat (rs:List ℕ) (bit:Bool):long rs≤5*flatCount rs.sum (index bit rs):=by
  induction rs generalizing bit with
  | nil=>simp [long,flatCount]
  | cons r rs ih=>
    have h:=flat_of_run bit r rs
    have p:=ih (!bit)
    simp only [long]
    split <;> omega

theorem flatCount_descent {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) (late:6300≤n+k):
    n+k < 500*flatCount (n+k) (descent n i k):=by
  let N:=n+k
  let j:=descent n i k
  have row:reversedEdge N j:=descent_reversed rev k
  obtain ⟨bit,rs,pos,len,code⟩:=represent N j row.1
  have mn:=minimum rs bit pos
  rw [len,code] at mn
  have area:=reversed_edge_area row
  let v:=mesh N j
  change v.b*v.d+_+_≤2^N at area
  have sq:(min v.b v.d)^2≤v.b*v.d:=by rw [pow_two];exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have low:(den rs).2^2≤4*2^rs.sum:=by rw [←mn,len];change min v.b v.d^2≤_;omega
  have small:=explicit_threshold pos (len.trans_ge late) low
  have bound:=long_le_flat rs bit
  rw [len,code] at bound
  dsimp only [N,j] at *;omega

#print axioms long_le_flat
#print axioms flatCount_descent
end MinkowskiSeparation.MixedGrowth.Chords

