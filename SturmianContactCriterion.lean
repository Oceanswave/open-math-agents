import SturmianAllSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def patches (s : ℕ → Bool) : Prop := ∀ C : ℕ, ∃ T : ℕ, ∃ α β : ℝ, ∃ flip : Bool,
    Irrational α ∧ 0 < α ∧ α < 1 ∧ ∀ i : ℕ, i < 400*(T+C+3) →
    s (T+i)=(if flip then !(digit α β i) else digit α β i)

theorem transfer_block {s w : ℕ → Bool} {T N : ℕ}
    (agree : ∀ i : ℕ, i < N → s (T+i)=w i) (a L : ℕ) (fit : a+L ≤ N) :
    block s (T+a) L=block w a L := by
  induction L with
  | zero=>rfl
  | succ L ih=>
    rw [block.eq_2,block.eq_2,ih (by omega),Nat.add_assoc,agree _ (by omega)]

theorem patches_repeat {s : ℕ → Bool}
    (supply : ∀ (α : ℝ), Irrational α → 0 < α → α < 1 → ∀ (β : ℝ) (C : ℕ),
      repeatWithin (digit α β) C (400*(C+3))) (patch : patches s) (C : ℕ) :
    ∃ a b t : ℕ, a < b ∧ b+C ≤ t ∧ block s a t=block s b t := by
  obtain ⟨T,α,β,flip,irr,lo,hi,h⟩:=patch C
  obtain ⟨a,b,t,lt,fit,large,eq⟩:=supply α irr lo hi β (T+C)
  have w : b+t ≤ 400*(T+C+3):=fit
  refine ⟨T+a,T+b,t,by omega,by omega,?_⟩
  cases flip
  · simp only [Bool.false_eq_true,if_false] at h
    rw [transfer_block h a t (by omega),transfer_block h b t w,eq]
  · simp only [if_true] at h
    rw [transfer_block h a t (by omega),transfer_block h b t w]
    have l:=flipped_block (digit α β) a t
    have r:=flipped_block (digit α β) b t
    omega

theorem bad_excludes_patches {x : ℝ} (nonneg : 0 ≤ x) (bad : BadlyApproximable x) :
    ¬patches (bit x) := by
  intro patch
  obtain ⟨C,limit⟩:=bounded_repeat_excess nonneg bad
  obtain ⟨a,b,t,lt,large,eq⟩:=patches_repeat
    (fun _ irr lo hi β c=>all_slopes_repeat irr lo hi β c) patch C
  exact not_lt_of_ge large (limit a b t lt eq)

#print axioms patches_repeat
#print axioms bad_excludes_patches
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

