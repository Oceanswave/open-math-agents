import DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

theorem pair_address {y:ℝ} (yp:0≤y) (yu:y<1) (n:ℕ):
    pair (bit y) n=((mesh n (address y n)).b,(mesh n (address y n)).d):=by
  induction n with
  | zero=>
    have zero:address y 0=0:=by
      unfold address;rw [pow_zero,one_mul];have z:=(Nat.floor_lt_one yp).mpr yu;omega
    rw [zero];rfl
  | succ n ih=>
    rw [pair,address_succ yp n]
    cases digit:bit y n
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left,Box.left,ih]
    · simp only [if_true,mesh_right,Box.right,ih]

theorem located_address {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0≤f x) (nd:Nondyadic (f x)) (n:ℕ):
    address (f x) n<2^n ∧ insideFarey (mesh n (address (f x) n)) x:=by
  obtain ⟨i,sz,lo,hi,l,r⟩:=locate hf hx n
  have strict:(2:ℝ)^n*f x<(i:ℝ)+1:=by
    apply lt_of_le_of_ne r
    intro eq
    apply nd n (i+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq
  have idx:address (f x) n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) yp)).mpr ⟨l,strict⟩
  rw [idx]
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp hi⟩

theorem inverse_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yr:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (finite:¬DyadicLiouville (f x)):
    ∃ C:ℕ,0<C ∧ ∀ k t p q:ℕ,0<t → 0<q → q<t^k →
      1≤((C^k*t:ℕ)+1:ℝ)*q^2*|x-(p:ℝ)/q|:=by
  obtain ⟨K,kp,mix⟩:=dyadic_mix yr.1 nd finite
  refine ⟨3*K,by positivity,?_⟩
  intro k t p q tp qp bound
  let n:=(3*K)^k*t
  obtain ⟨sz,pos⟩:=located_address hf hx yr.1 nd n
  have h:q<height (bit (f x)) n:=bound.trans_le (arbitrary_power kp mix k t tp)
  unfold height at h
  rw [pair_address yr.1 yr.2] at h
  exact height_separates sz qp h pos

#print axioms inverse_height
end MinkowskiSeparation.MixedGrowth

