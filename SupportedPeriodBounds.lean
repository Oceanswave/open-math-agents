import SturmianLargeDenominators
import SupportRepeatEquivalence
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def boundedPowers (s : ℕ → Bool) : Prop := ∃ K : ℕ, ∀ a d H : ℕ, 0 < d →
    (∀ i : ℕ,i+d < H → s (a+i)=s (a+(i+d))) → H ≤ 2*a+3*d+K

theorem block_from_period {s : ℕ → Bool} {a d H : ℕ}
    (per : ∀ i : ℕ,i+d < H → s (a+i)=s (a+(i+d))) (t : ℕ) (fit : t+d ≤ H) :
    block s a t=block s (a+d) t := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have digitEq:s (a+t)=s (a+d+t):=by
      rw [show a+d+t=a+(t+d) by omega]
      exact per t (by omega)
    rw [block.eq_2,block.eq_2,ih (by omega),digitEq]

theorem bounded_powers_of_not_scaled {s : ℕ → Bool} (fail : ¬scaledRepeats s) : boundedPowers s := by
  unfold scaledRepeats at fail
  push_neg at fail
  obtain ⟨D,limit⟩:=fail
  refine ⟨D,?_⟩
  intro a d H dp per
  by_contra! large
  apply limit a (a+d) (H-d) (by omega) (by omega)
  exact block_from_period per _ (by omega)

theorem scaled_from_cutoff {s : ℕ → Bool} (geometry : boundedPowers s → longPatches s) :
    scaledRepeats s := by
  by_contra fail
  exact fail (large_ratio_repeat (geometry (bounded_powers_of_not_scaled fail)))

theorem repeat_from_scaled {s : ℕ → Bool} (h : scaledRepeats s) (C : ℕ) :
    ∃ N,repeatWithin s C N := by
  obtain ⟨a,b,t,lt,margin,eq⟩:=h (200*C)
  exact ⟨b+t,a,b,t,lt,le_rfl,by omega,eq⟩

#print axioms bounded_powers_of_not_scaled
#print axioms scaled_from_cutoff
#print axioms repeat_from_scaled
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

