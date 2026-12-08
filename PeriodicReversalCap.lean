import ReversedRationalInterior
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks

theorem matrix_bits (k t:ℕ) (fit:t<2^k):
    let w:=mat k t
    0<w.a ∧ 0<w.d ∧ (0<w.b ↔ 0<t) ∧ (0<w.c ↔ t+1<2^k):=by
  induction k generalizing t with
  | zero=>
    have a:t=0:=by simpa using fit
    subst t;decide
  | succ k ih=>
    have half:t/2<2^k:=by rw [pow_succ] at fit;omega
    obtain ⟨a,d,b,c⟩:=ih (t/2) half
    rw [mat,pow_succ]
    split <;> rename_i h
    · simp only [Mtx.goL]
      omega
    · simp only [Mtx.goR]
      omega

theorem matrix_double {k t:ℕ} (mix:0<t ∧ t+1<2^k) (b d:ℕ):
    let v:=(mat k t).act (b,d)
    2*(b+d)≤v.1+v.2 := by
  obtain ⟨a,d',B,C⟩:=matrix_bits k t (by omega)
  have b':=B.mpr mix.1
  have c':=C.mpr mix.2
  have gain (x y:ℕ) (xp:0<x):y≤x*y:=Nat.le_mul_of_pos_left _ xp
  dsimp only [Mtx.act]
  linarith only [gain _ b a,gain _ d b',gain _ b c',gain _ d d']

theorem repetition_growth {k t:ℕ} (mix:0<t ∧ t+1<2^k) (n i s:ℕ) :
    let v:=mesh (n+k*s) (repeatedIndex (2^k) t i s)
    2^s*((mesh n i).b+(mesh n i).d) ≤ v.b+v.d := by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    let m:=n+k*s
    let j:=repeatedIndex (2^k) t i s
    have eq:=at_block k m j t (by omega)
    rw [Nat.mul_comm (2^k) j] at eq
    have l:=congrArg Prod.fst eq
    have r:=congrArg Prod.snd eq
    change (mesh (m+k) (j*2^k+t)).b=((mat k t).act ((mesh m j).b,(mesh m j).d)).1 at l
    change (mesh (m+k) (j*2^k+t)).d=((mat k t).act ((mesh m j).b,(mesh m j).d)).2 at r
    have growth:=matrix_double mix (mesh m j).b (mesh m j).d
    change 2^s*((mesh n i).b+(mesh n i).d)≤(mesh m j).b+(mesh m j).d at ih
    dsimp only
    rw [show n+k*(s+1)=m+k by dsimp[m];ring,repeatedIndex]
    change 2^(s+1)*_≤(mesh (m+k) (j*2^k+t)).b+(mesh (m+k) (j*2^k+t)).d
    rw [l,r,pow_succ]
    linarith only [growth,ih]

theorem mixed_period_cap {n i k t s:ℕ} (mix:0<t ∧ t+1<2^k)
    (rev:reversedEdge (n+k*s) (repeatedIndex (2^k) t i s)) : s+1 < n+k := by
  have K:0<k:=by
    cases k with
    | zero=>simp at mix
    | succ k=>omega
  have upper:=repeated_farey_floor K (by omega) rev
  have lower:=repetition_growth mix n i s
  dsimp only at upper lower
  have growth:2≤(mesh n i).b+(mesh n i).d:=by
    have a:0<(mesh n i).b:=positive ..
    have b:0<(mesh n i).d:=positive ..
    omega
  have rhs:2^n*(2^k-1)<2^(n+k):=by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by have:=Nat.two_pow_pos k;omega) (Nat.two_pow_pos _)
  have left:2^(s+1)≤2^s*((mesh n i).b+(mesh n i).d):=by rw [pow_succ];exact Nat.mul_le_mul_left _ growth
  have lt:=left.trans_lt (lower.trans_lt (upper.trans_lt rhs))
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) h)) lt

#print axioms matrix_bits
#print axioms repetition_growth
#print axioms mixed_period_cap
end MinkowskiSeparation.MixedGrowth.Chords

