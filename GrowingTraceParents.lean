import TraceBirthData
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

theorem parent_lengths_mono:
    Monotone (fun i=>(stage i).m) ∧ Monotone (fun i=>(stage i).n):=by
  constructor <;> apply monotone_nat_of_le_succ <;> intro i
  · change (stage i).m ≤ (stage i).next.m
    unfold next;split <;> simp [TraceBracket.length]
  · change (stage i).n ≤ (stage i).next.n
    unfold next;split <;> simp [TraceBracket.length]

theorem both_parents_grow (B:ℕ):∃I:ℕ,∀i ≥ I,B ≤ min (stage i).m (stage i).n:=by
  obtain ⟨⟨u,uh,uc⟩,⟨d,dh,dc⟩⟩:=later_trace_choices B
  have l:(stage (u+1)).n=(stage u).length:=by change (stage u).next.n=_;simp [next,uc]
  have h:(stage (d+1)).m=(stage d).length:=by change (stage d).next.m=_;simp [next,dc]
  refine ⟨max (u+1) (d+1),fun i fit=>le_min ?_ ?_⟩
  · have le_:=parent_lengths_mono.1 (by omega : d+1 ≤ i)
    change (stage (d+1)).m ≤ (stage i).m at le_
    rw [h] at le_;have:=stage_height d;omega
  · have le_:=parent_lengths_mono.2 (by omega : u+1 ≤ i)
    change (stage (u+1)).n ≤ (stage i).n at le_
    rw [l] at le_;have:=stage_height u;omega

theorem inherited_rate_floor {B:ℕ} (big:7 ≤ B)
    (lower:∀i, B ≤ (stage i).length → 1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i)):
    ∀i,let v:=stage i
      (B ≤ v.m → 1/(v.m:ℝ)^70 ≤ upperMagnitude v) ∧
      (B ≤ v.n → 1/(v.n:ℝ)^70 ≤ lowerMagnitude v):=by
  intro i
  induction i with
  | zero=>change (B ≤ 5 → _) ∧ (B ≤ 6 → _);constructor <;> omega
  | succ i ih=>
    let v:=stage i
    change (B ≤ v.m → _) ∧ (B ≤ v.n → _) at ih
    change (B ≤ v.next.m → 1/(v.next.m:ℝ)^70 ≤ upperMagnitude v.next) ∧
      (B ≤ v.next.n → 1/(v.next.n:ℝ)^70 ≤ lowerMagnitude v.next)
    have coord:=(birth_coordinates i).2.2
    change anchorRate v.next (!v.contracting)=newMagnitude v at coord
    cases e:v.contracting
    · simp [e,next,upperMagnitude,anchorRate] at coord
      have eq:newMagnitude v=rate v.numerator v.length:=coord.symm
      simpa [e,next,upperMagnitude,lowerMagnitude] using
        (And.intro (fun fit:B ≤ v.length=>(lower i fit).trans_eq eq) ih.2)
    · simp [e,next,lowerMagnitude,anchorRate] at coord
      have eq:newMagnitude v= -rate v.numerator v.length:=coord.symm
      simpa [e,next,upperMagnitude,lowerMagnitude] using
        (And.intro ih.1 (fun fit:B ≤ v.length=>(lower i fit).trans_eq eq))

theorem polynomial_parent_lengths {B:ℕ} (big:7 ≤ B)
    (lower:∀i, B ≤ (stage i).length → 1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i))
    (i:ℕ) (late:B ≤ min (stage i).m (stage i).n):
    let v:=stage i
    (v.length:ℝ) ≤ (1+(logDet (stage 0)+9/128))*((min v.m v.n:ℕ):ℝ)^70:=by
  let v:=stage i
  let D:=logDet (stage 0)+9/128
  obtain ⟨a,b⟩:=inherited_rate_floor big lower i
  obtain ⟨h,k⟩:=determinant_controls_rates i
  change (v.n:ℝ)*upperMagnitude v ≤ D at h
  change (v.m:ℝ)*lowerMagnitude v ≤ D at k
  obtain ⟨lm,ln⟩:=le_min_iff.mp late
  have both {s t:ℕ} {q:ℝ} (sz:B ≤ s) (floor_:1/(s:ℝ)^70 ≤ q) (bound:(t:ℝ)*q ≤ D):
      (s:ℝ)+t ≤ (1+D)*(s:ℝ)^70:=by
    have one:1 ≤ (s:ℝ):=by exact_mod_cast (by omega : 1 ≤ s)
    have pos:0<(s:ℝ)^70:=by positivity
    have slope:1 ≤ q*(s:ℝ)^70:=(div_le_iff₀ pos).mp floor_
    have ratio:(t:ℝ) ≤ D*(s:ℝ)^70:=by
      nlinarith only [mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg t (α:=ℝ)),mul_le_mul_of_nonneg_right bound pos.le]
    have own:(s:ℝ) ≤ (s:ℝ)^70:=by simpa using (pow_le_pow_right₀ one (by decide : 1 ≤ 70))
    linarith only [ratio,own]
  change ((v.m+v.n:ℕ):ℝ) ≤ (1+D)*((min v.m v.n:ℕ):ℝ)^70
  rw [Nat.cast_add]
  by_cases left:v.m ≤ v.n
  · rw [Nat.min_eq_left left];exact both (s:=v.m) (t:=v.n) (q:=upperMagnitude v) lm (a lm) h
  · have right:v.n ≤ v.m:=by omega
    rw [Nat.min_eq_right right,add_comm (v.m:ℝ) (v.n:ℝ)]
    exact both (s:=v.n) (t:=v.m) (q:=lowerMagnitude v) ln (b ln) k

#print axioms both_parents_grow
#print axioms inherited_rate_floor
#print axioms polynomial_parent_lengths
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

