import FiveSplitSweepRows
import FareyChordCoordinates
namespace MinkowskiSeparation.LevelTest
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords

theorem bounded_indices {h L U:ℕ} {a b:ℚ} (left:(L:ℚ)≤a*2^h) (right:b*2^h≤(U:ℚ)):
    (indices h a b).length≤U+1-L ∧ ∀j∈indices h a b,L≤j ∧ j≤U:=by
  have lo:L≤⌈a*2^h⌉₊:=by exact_mod_cast left.trans (Nat.le_ceil _)
  have hi:=Nat.floor_le_of_le right
  simp only [indices,List.length_range',List.mem_range'_1]
  constructor
  · omega
  · intro j mem;omega

def middleQ (s:Box):ℚ:=((2*s.j+1:ℕ):ℚ)/(2*s.m:ℕ)
theorem relative_halves (n i d:ℕ):
    let s:=mesh n i;let h:=n+(d+1);let k:=2^d;let B:=2^(d+1)*i
    ((indices h (lowerQ s) (middleQ s)).length≤k+1 ∧
      ∀j∈indices h (lowerQ s) (middleQ s), B≤j ∧ j≤B+k) ∧
    ((indices h (middleQ s) (upperQ s)).length≤k+1 ∧
      ∀j∈indices h (middleQ s) (upperQ s), B+k≤j ∧ j≤B+2*k):=by
  dsimp only
  let s:=mesh n i
  have p:0<(2:ℚ)^n:=by positivity
  have lo:((i:ℚ)/2^n)≤lowerQ s:=by
    simpa [s,mesh,lowerQ] using ((le_max_left ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b)).trans (le_max_right (5/12:ℚ) _))
  have hi:upperQ s≤((i:ℚ)+1)/2^n:=by
    change min _ (min _ _)≤_
    simpa [s,mesh] using ((min_le_right (3/7:ℚ) _).trans (min_le_left (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d)))
  have scale (q:ℚ):(q/2^n)*(2:ℚ)^(n+(d+1))=q*2^(d+1):=by rw [pow_add];field_simp
  have a:((2^(d+1)*i:ℕ):ℚ)≤lowerQ s*2^(n+(d+1)):=by
    have hh:=mul_le_mul_of_nonneg_right lo (show 0≤(2:ℚ)^(n+(d+1)) by positivity)
    rw [scale] at hh
    push_cast;simpa only [mul_comm (2^(d+1):ℚ)] using hh
  have b:upperQ s*2^(n+(d+1))≤((2^(d+1)*i+2*2^d:ℕ):ℚ):=by
    have hh:=mul_le_mul_of_nonneg_right hi (show 0≤(2:ℚ)^(n+(d+1)) by positivity)
    rw [scale] at hh
    push_cast;rw [pow_succ];linarith only [hh,show ((i:ℚ)+1)*2^(d+1)=2^d*2*i+2*2^d by rw [pow_succ];ring]
  have c:middleQ s*2^(n+(d+1))=((2^(d+1)*i+2^d:ℕ):ℚ):=by
    simp only [middleQ,s,mesh,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,pow_add,pow_succ]
    field_simp <;> ring
  obtain ⟨ls,li⟩:=bounded_indices a c.le
  obtain ⟨rs,ri⟩:=bounded_indices c.ge b
  dsimp only [s] at ls rs
  exact ⟨⟨by omega,li⟩,⟨by omega,ri⟩⟩

def pointFrom (P Q:Frac) (d k:ℕ):ℚ:=
  let v:=combine P Q (weights d k)
  (v.1:ℚ)/v.2

theorem suffix_point (n i d k:ℕ) (fit:k≤2^d):
    pointQ (n+d) (2^d*i+k)=pointFrom (vertex n i) (vertex n (i+1)) d k:=by
  simp only [pointQ,pointFrom,vertex_coordinates _ _ _ _ fit]

theorem split_relative_criterion:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n i:ℕ,splitCandidate n i → ∃d:ℕ,fastSplit (mesh n i) (n+(d+1))=true:=by
  rw [five_iff_fast_sweeps]
  constructor
  · intro all_ n i cand
    obtain ⟨k,hk⟩:=all_ n i cand
    exact ⟨k,by simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fast_persists cand.1 k (n+1) hk⟩
  · intro all_ n i cand
    obtain ⟨d,ok⟩:=all_ n i cand
    exact ⟨_,ok⟩
#print axioms bounded_indices
#print axioms relative_halves
#print axioms suffix_point
#print axioms split_relative_criterion
end MinkowskiSeparation.LevelTest
