import FiveWindowFrequency
import IntegerRecurrentSeparation
import FixedContactExcluded
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset

def censusVertex (n j:ℕ):Prop:=
  5*(vertex n j).2<12*(vertex n j).1 ∧ 7*(vertex n j).1<3*(vertex n j).2 ∧
  n+2<(vertex n j).2+2^(vertex n j).2 ∧
  29*((vertex n j).2*|intGap n j|:ℤ)^2<((2:ℤ)^n)^2

instance (n j:ℕ):Decidable (censusVertex n j):=by unfold censusVertex;infer_instance

def occupiedRow (n:ℕ):ℕ:=if ∃j:Fin (2^n+1),censusVertex n j then 1 else 0
def occupiedCount (N:ℕ):ℕ:=∑m∈range (N+1),occupiedRow m

theorem occupied_of_hit {n i:ℕ} (rev:reversedEdge n i) (hit:squaredHit n i):occupiedRow n=1:=by
  obtain ⟨j,mem,fit,_,l,r,small⟩:=hit_rare (Q:=0) (by simp) rev hit
  have h:=arithmetic_height rev
  have age:n+2<(vertex n j).2+2^(vertex n j).2:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact h.1
    · exact h.2
  apply if_pos
  exact ⟨⟨j,by omega⟩,l,r,age,small⟩

theorem charge_five {n i:ℕ} (rev:reversedEdge n i) (k:ℕ):
    flatUnit (n+(k+5)) (descent n i (k+5))≤occupiedRow (n+k)+occupiedRow (n+(k+5)):=by
  unfold flatUnit
  split
  · rename_i h
    let j:=descent n i (k+5)
    have par:j/32=descent n i k:=descent_parent n i k 5
    have last:j%32=0 ∨ j%32=31:=h.2
    have word:j=descent n i k*32 ∨ j=descent n i k*32+31:=by omega
    have new_:reversedEdge ((n+k)+5) j:=Nat.add_assoc n k 5 ▸ descent_reversed rev (k+5)
    rcases squared_five (descent_reversed rev k) new_ word with l|r
    · rw [occupied_of_hit (descent_reversed rev k) l];omega
    · rw [←Nat.add_assoc,occupied_of_hit new_ r];omega
  · omega

theorem flat_after_seed (n i k:ℕ):flatCount (n+(k+5)) (descent n i (k+5))=
    flatCount (n+4) (descent n i 4)+∑h∈range (k+1),flatUnit (n+(h+5)) (descent n i (h+5)):=by
  have step (t:ℕ):flatCount (n+(t+1)) (descent n i (t+1))=
      flatCount (n+t) (descent n i t)+flatUnit (n+(t+1)) (descent n i (t+1)):=by
    have parent:=descent_parent n i t 1
    simpa only [Nat.add_assoc] using
      (show flatCount ((n+t)+1) (descent n i (t+1))=flatCount (n+t) (descent n i t)+flatUnit ((n+t)+1) (descent n i (t+1)) by
        rw [flatCount];rw [show descent n i (t+1)/2=descent n i t from parent])
  induction k with
  | zero=>simpa using step 4
  | succ k ih=>
    rw [sum_range_succ,←Nat.add_assoc (flatCount (n+4) _) _ _,←ih]
    exact step (k+5)

theorem occupied_slice (start_ len N:ℕ) (bound:start_+len≤N+1):
    ∑h∈range len,occupiedRow (start_+h) ≤ occupiedCount N:=by
  have split_:=Finset.sum_range_add occupiedRow start_ len
  have bigger:=Finset.sum_le_sum_of_subset_of_nonneg (f:=occupiedRow) (Finset.range_mono bound)
    (fun _ _ _=>Nat.zero_le _)
  change _≤∑m∈range (N+1),occupiedRow m
  omega

theorem occupied_density {n i:ℕ} (rev:reversedEdge n i) {N:ℕ} (initial:n+5≤N) (late:6300≤N):
    N<500*(n+4)+1000*occupiedCount N:=by
  let k:=N-n-5
  have eq:n+(k+5)=N:=by dsimp [k];omega
  have many:=flatCount_descent rev (k+5) (eq ▸ late)
  rw [flat_after_seed] at many
  have bas:=flatCount_le (n+4) (descent n i 4)
  have charge:=Finset.sum_le_sum (s:=range (k+1)) (fun h _=>charge_five rev h)
  rw [sum_add_distrib] at charge
  have first:=occupied_slice n (k+1) N (by omega)
  have second:=occupied_slice (n+5) (k+1) N (by omega)
  have same:(∑h∈range (k+1),occupiedRow (n+(h+5)))=∑h∈range (k+1),occupiedRow ((n+5)+h):=by
    apply sum_congr rfl;intro h _;congr 1;omega
  rw [same] at charge
  omega

theorem five_of_sparse_occupied (sparse:∀C:ℕ,∃N:ℕ,C+1000*occupiedCount N<N):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_no_reversed_edge.mpr
  intro n i w
  obtain ⟨N,small⟩:=sparse (6300+500*(n+4))
  have big:=occupied_density w (N:=N) (by omega) (by omega)
  omega

#print axioms occupied_density
#print axioms five_of_sparse_occupied
end MinkowskiSeparation.MixedGrowth.Chords

