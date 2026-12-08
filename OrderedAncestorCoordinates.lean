import OrderedFanAncestors
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

noncomputable def ancestorError (b h r i:ℕ) (s:Bool):ℝ:=
    (relativeDen b h r i)^2*(z b h s+relativeIndex b h r i s*mass b h)-
      relativeDet b h r i s*relativeDen b h r i

theorem ancestor_floor {c:ℝ} (floor_:floorBound c) (b h k i:ℕ) (s:Bool)
    (lo:13*2^k ≤ i) (hi:i ≤ 14*2^k):c ≤ |ancestorError b h (5+k) i s|:=by
  change c ≤ |(relativeDen ..)^2*(_+_*_)-_*_|
  rw [←scaled_ancestor,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have e:|orient s|=1:=by cases s <;> norm_num [orient]
  rw [e,one_mul];exact floor_ k i lo hi

theorem ancestor_oriented_floor {c:ℝ} (floor_:floorBound c) {b h k d i:ℕ} (s:Bool)
    (w:inner b h) (ord:orderedRow (b+1)) (center:0<signedDisp b h s)
    (age:k+d=b+1) (lo:13*2^k ≤ i) (hi:i ≤ 14*2^k)
    (towards:0 ≤ relativeIndex b h (5+k) i s):c ≤ ancestorError b h (5+k) i s:=by
  have old:=ancestor_floor floor_ b h k i s lo hi
  let K:=2^d*i
  have lev:level b=5+k+d:=by unfold level;omega
  have dy:relativeIndex b h (5+k) i s=orient s*((K:ℝ)-anchor h):=by
    unfold relativeIndex K;push_cast;rw [lev];simp only [pow_add];field_simp <;> ring
  rw [dy] at towards
  have side:if s then anchor h ≤ K else K ≤ anchor h:=by
    cases s
    · simp only [orient,Bool.false_eq_true,if_false,neg_one_mul,neg_nonneg,sub_nonpos] at towards ⊢
      exact_mod_cast towards
    · simp only [orient,if_true,one_mul,sub_nonneg] at towards ⊢
      exact_mod_cast towards
  have mon (j:ℕ):2^d*(j*2^k)=j*2^(b+1):=by rw [←age,pow_add];ring
  have l:=Nat.mul_le_mul_left (2^d) lo
  have r:=Nat.mul_le_mul_left (2^d) hi
  rw [mon] at l r
  have pos:=birth_side_positive w s ord center l r side
  rw [lev,disp_promote] at pos
  have eq:=scaled_ancestor b h (5+k) i s
  change _=ancestorError b h (5+k) i s at eq
  have ap:0 ≤ ancestorError b h (5+k) i s:=eq ▸ mul_nonneg (sq_nonneg _) pos.le
  rwa [abs_of_nonneg ap] at old

theorem even_coordinates (b h r i:ℕ) (s:Bool):
    relativeDen b h (r+1) (2*i)=relativeDen b h r i ∧
    relativeDet b h (r+1) (2*i) s=relativeDet b h r i s ∧
    relativeIndex b h (r+1) (2*i) s=relativeIndex b h r i s:=by
  unfold relativeDen relativeDet relativeIndex den
  rw [even_vertex]
  refine ⟨rfl,rfl,?_⟩
  push_cast;rw [pow_succ];field_simp

theorem odd_coordinates (b h r i:ℕ) (s:Bool):
    relativeDen b h (r+1) (2*i+1)=relativeDen b h r i+relativeDen b h r (i+1) ∧
    relativeDet b h (r+1) (2*i+1) s=relativeDet b h r i s+relativeDet b h r (i+1) s ∧
    2*relativeIndex b h (r+1) (2*i+1) s=relativeIndex b h r i s+relativeIndex b h r (i+1) s:=by
  unfold relativeDen relativeDet relativeIndex den
  rw [odd_vertex]
  simp only [add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  rw [pow_succ]
  constructor
  · ring
  constructor
  · ring
  · field_simp;ring

#print axioms ancestor_floor
#print axioms ancestor_oriented_floor
#print axioms even_coordinates
#print axioms odd_coordinates
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

