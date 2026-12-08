import TraceBirthData
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket OMA.S_oeis_a048820
noncomputable section

theorem long_run_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀i j:ℕ,
    let v:=stage i
    let b:=v.length
    let r:=b^67
    let g:=6*(j+1)+1
    100 ≤ b → newMagnitude v < 1/(b:ℝ)^70 → g<b → 2/(4:ℝ)^j < 1/(10*(b:ℝ)) →
    ∀T, N ≤ T → stageLegal x ((i+1)+1) T →
      stageLegal x ((i+1)+(r+1)) (T+r*g) ∧ r*b ≤ (stage ((i+1)+(r+1))).length:=by
  obtain ⟨N,fast⟩:=stage_fast_cutoff hf c
  refine ⟨N,?_⟩
  intro i j v b r g big tiny fit gap T late legal
  let d:=!v.contracting
  have persist:=large_birth_run i big tiny
  let a:=movingLength v.next d
  change ∀k ≤ r+1, (stage ((i+1)+k)).contracting=d ∧ anchorLength (stage ((i+1)+k)) d=b ∧
    movingLength (stage ((i+1)+k)) d=a+k*b ∧ 1/(10*(b:ℝ)) < movingRate (stage ((i+1)+k)) d at persist
  have each (k:ℕ) (cap:k ≤ r):stageLegal x ((i+1)+(k+1)) (T+k*g):=by
    induction k with
    | zero=>simpa only [zero_mul,Nat.add_zero] using legal
    | succ k ih=>
      let z:=stage ((i+1)+(k+1))
      obtain ⟨side,al,ml,_⟩:=persist (k+1) (by omega)
      obtain ⟨_,_,_,nextRate⟩:=persist (k+2) (by omega)
      have side':z.contracting=d:=side
      change movingLength z d=a+(k+1)*b at ml
      have len:b ≤ movingLength z d:=by rw [ml,Nat.succ_mul];omega
      have room:g<updatedLength z:=by
        have e:updatedLength z=movingLength z d:=by simp only [updatedLength,movingLength,side']
        exact e ▸ fit.trans_le len
      have step: newMagnitude z=movingRate z.next d:=(oriented_step _ d side).2.2.2.2.2
      have diff:2/(4:ℝ)^j<newMagnitude z:=step ▸ gap.trans nextRate
      have hit:=fast ((i+1)+(k+1)) (T+k*g) j (by omega) (ih (by omega)) room diff
      change stageLegal x ((i+1)+((k+1)+1)) (T+k*g+6*(j+1)+1) at hit
      have id:T+(k+1)*g=T+k*g+6*(j+1)+1:=by
        rw [Nat.succ_mul];change T+(k*g+(6*(j+1)+1))=T+k*g+6*(j+1)+1;omega
      rwa [id]
  refine ⟨each r le_rfl,?_⟩
  obtain ⟨_,al,ml,_⟩:=persist (r+1) le_rfl
  rw [oriented_length _ d,al,ml,Nat.succ_mul]
  omega

theorem large_length_budget (i:ℕ):
    lengthBudget ((i+1)+1) ≤ 12*(stage i).length:=by
  have one (k:ℕ):(stage (k+1)).length ≤ 2*(stage k).length:=by
    have ⟨up,l⟩:=next_retained_sum (stage k)
    change (stage k).next.length ≤ 2*(stage k).length
    omega
  have a:=one i
  have b:=one (i+1)
  have c:=one ((i+1)+1)
  unfold lengthBudget
  omega

theorem cutoff_multiplier {b K N C:ℕ} (big:1000*(K*12^64+N+C+4) ≤ b):
    800*(K*(12*b)^64+N+C+3) < b^67*b:=by
  have pos:1 ≤ b:=by omega
  have u:1 ≤ b^64:=Nat.one_le_pow _ _ pos
  have b3:b ≤ b^4:=by simpa using Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1 ≤ 4)
  have high:800*(K*12^64+N+C+3)<b^4:=by omega
  have rhs:=Nat.mul_lt_mul_of_pos_right high (by omega : 0<b^64)
  have inc:=Nat.le_mul_of_pos_right (N+C+3) (by omega : 0<b^64)
  rw [mul_pow]
  calc
    800*(K*(12^64*b^64)+N+C+3) ≤ 800*((K*12^64+N+C+3)*b^64):=by
      rw [show (K*12^64+N+C+3)*b^64=K*(12^64*b^64)+(N+C+3)*b^64 by ring];omega
    _ = (800*(K*12^64+N+C+3))*b^64:=by ring
    _ < b^4*b^64:=rhs
    _ = b^67*b:=by ring

theorem eventual_rate_lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃B:ℕ,∀i, B ≤ (stage i).length → 1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i):=by
  obtain ⟨N,advance⟩:=long_run_cutoff hf c
  obtain ⟨K,poly⟩:=polynomial_stage_cutoff hf c
  obtain ⟨C,require_⟩:=necessary_cutoff_growth hf c
  obtain ⟨B,context⟩:=small_context_for_polynomial 1 10 (by norm_num)
  refine ⟨max (max 100 B) (1000*(K*12^64+N+C+4)),?_⟩
  intro i big
  let v:=stage i
  let b:=v.length
  let r:=b^67
  change max (max 100 B) _ ≤ b at big
  by_contra! tiny
  have ⟨j,cost,gap⟩:=context b (by omega)
  rw [pow_one] at gap
  let g:=6*(j+1)+1
  change 1000*g ≤ b at cost
  have size:g<b:=by dsimp [g] at *;omega
  obtain ⟨T,bound,legal⟩:=poly ((i+1)+1)
  have limit:T ≤ K*(12*b)^64:=bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (large_length_budget i) _))
  obtain ⟨more,length_⟩:=advance i j (by change 100 ≤ b;omega) tiny size gap (T+N) (by omega) (stage_legal_later (by omega) legal)
  have required:=require_ (T+N+r*g) _ more
  have contradiction_:=cutoff_multiplier (b:=b) (K:=K) (N:=N) (C:=C) (by omega)
  have grow:=Nat.mul_le_mul_left r cost
  change r*b ≤ (stage ((i+1)+(r+1))).length at length_
  change (stage ((i+1)+(r+1))).length ≤ 400*(T+N+r*g+C+3) at required
  change 800*(K*(12*b)^64+N+C+3)<r*b at contradiction_
  rw [show r*(1000*g)=1000*(r*g) by ring] at grow
  omega

#print axioms long_run_cutoff
#print axioms eventual_rate_lower
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

