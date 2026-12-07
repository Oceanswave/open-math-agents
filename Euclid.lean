import Box

namespace PowerfulEuclid

structure Frame where
  b : ℕ
  a : ℕ
  u : ℕ
  v : ℕ
  s : ℤ
  deriving Repr, DecidableEq

def step (f : Frame) : Frame :=
  ⟨f.a,f.b%f.a,f.v+(f.b/f.a)*f.u,f.u,-f.s⟩

def stop (h : ℕ) (f : Frame) : Frame :=
  if again : h<f.a then stop h (step f) else f
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

structure Valid (H M t : ℕ) (f : Frame) : Prop where
  descending : f.a<f.b
  above : H<f.b
  positive : 0<f.u
  sign : f.s=1 ∨ f.s= -1
  determinant : f.a*f.v+f.b*f.u=M
  lineA : ∃ i : ℤ, (f.a:ℤ)=(t:ℤ)*f.s*f.u+(M:ℤ)*i
  lineB : ∃ j : ℤ, (f.b:ℤ)= -(t:ℤ)*f.s*f.v+(M:ℤ)*j

theorem start {H M t : ℕ} (large : H<M) (small : t<M) :
    Valid H M t ⟨M,t,1,0,1⟩ :=
  ⟨small,large,Nat.zero_lt_one,Or.inl rfl,by simp,⟨0,by simp⟩,⟨1,by simp⟩⟩

theorem step_valid {H M t : ℕ} {f : Frame} (inv : Valid H M t f)
    (again : H<f.a) : Valid H M t (step f) := by
  have gcdstep := Nat.div_add_mod f.b f.a
  have divided : 0<f.b/f.a := Nat.div_pos inv.descending.le (by omega)
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have integral : (f.a:ℤ)*(f.b/f.a:ℕ)+(f.b%f.a:ℕ)=f.b := by exact_mod_cast gcdstep
  refine ⟨Nat.mod_lt _ (by omega),again,?_,?_,?_,?_,?_⟩
  · dsimp [step]
    have := Nat.mul_pos divided inv.positive
    omega
  · dsimp [step];rcases inv.sign with a|a <;> simp [a]
  · dsimp [step]
    calc _ = f.a*f.v+(f.a*(f.b/f.a)+f.b%f.a)*f.u := by ring
         _ = M := by rw [gcdstep,inv.determinant]
  · refine ⟨j-(f.b/f.a:ℕ)*i,?_⟩
    dsimp [step]
    try simp only [Nat.cast_add,Nat.cast_mul]
    linear_combination (norm := (push_cast; ring)) integral + hj - ((f.b/f.a:ℕ):ℤ)*hi
  · refine ⟨i,?_⟩
    dsimp [step];linear_combination hi

theorem stop_valid {H M t : ℕ} (f : Frame) (inv : Valid H M t f) :
    Valid H M t (stop H f) ∧ (stop H f).a≤H := by
  rw [stop]
  split
  next again => exact stop_valid (step f) (step_valid inv again)
  next done => exact ⟨inv,by omega⟩
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The extended Euclidean algorithm constructs the required bounded
remainder basis from the modulus and a canonical modular slope. -/
theorem finite_basis {H M t : ℕ} (large : H<M) (small : t<M) :
    let f := stop H ⟨M,t,1,0,1⟩
    Valid H M t f ∧ f.a≤H := stop_valid _ (start large small)

end PowerfulEuclid
