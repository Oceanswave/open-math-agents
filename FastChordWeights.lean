import TangentForbiddenWords
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def adjacentWeights (n j:ℕ):Frac×Frac:=match n with
  | 0=>(weights 0 j,weights 0 (j+1))
  | n+1=>let p:=adjacentWeights n (j/2)
         let sum:=add p.1 p.2
         if j%2=0 then (p.1,sum) else (sum,p.2)

theorem adjacent_eq (n j:ℕ):adjacentWeights n j=(weights n j,weights n (j+1)):=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    rw [adjacentWeights,ih]
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have nxt:(j+1)%2≠0:=by omega
      have div:(j+1)/2=j/2:=by omega
      simp [weights,h,nxt,div]
    · have nxt:(j+1)%2=0:=by omega
      have div:(j+1)/2=j/2+1:=by omega
      simp [weights,h,nxt,div]

def fastAbove (N l j k:ℕ):Prop:=
  let L:=(adjacentWeights N l).1;let J:=(adjacentWeights N j).1;let R:=(adjacentWeights N k).1
  let a:=((j:ℤ)+1-l)*det L R;let b:=((k:ℤ)-l)*det L J
  l < j ∧ j < k ∧ k≤2^N ∧ 0 < det L J ∧ 0 < det J R ∧ a*J.1 < b*R.1 ∧ a*J.2≤b*R.2

instance (N l j k:ℕ):Decidable (fastAbove N l j k):=by unfold fastAbove;infer_instance

theorem fast_sound {N l j k:ℕ} (h:fastAbove N l j k):above N l j k:=by
  simpa only [fastAbove,above,adjacent_eq] using h

#print axioms fast_sound
end MinkowskiSeparation.MixedGrowth.Chords

