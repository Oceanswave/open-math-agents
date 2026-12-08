import ContactRepeatTest
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def repeatWithin (s:ℕ → Bool) (C N:ℕ):Prop:=
  ∃ a b t:ℕ, a < b ∧ b+t ≤ N ∧ b+C ≤ t ∧ block s a t=block s b t

theorem hit_bounds {s:ℕ → Bool} {C q q' N:ℕ} (qp:0 < q) (room:4*q+3*C+2 ≤ N)
    (no:¬repeatWithin s C N) (hit:ℕ → Prop)
    (copy:∀ a L:ℕ, (∀ i:ℕ, a ≤ i → i ≤ a+L → ¬hit i) → block s a L=block s (a+q) L)
    (spaced:∀ i j:ℕ, i < j → hit i → hit j → i+q' ≤ j):
    ∃ t:ℕ, hit t ∧ t ≤ q+C ∧ q' ≤ t+q+C+2 := by
  classical
  have required (a:ℕ) (fits:2*(a+q)+C ≤ N):
      ∃ i:ℕ, a ≤ i ∧ i ≤ a+(a+q+C) ∧ hit i:=by
    by_contra! miss
    exact no ⟨a, a+q, a+q+C, by omega, by omega, le_rfl, copy _ _ miss⟩
  obtain ⟨t, _, upper, ht⟩:=required 0 (by omega)
  obtain ⟨v, after, cap, hv⟩:=required (t+1) (by omega)
  have d:=spaced t v (by omega) ht hv
  exact ⟨t, ht, by omega, by omega⟩

theorem schedule_repeat (s:ℕ → Bool) (q:ℕ → ℕ) (hit:ℕ → ℕ → Prop) (C:ℕ)
    (initial:q 0=1) (growth:∀ k:ℕ, q k < q (k+1))
    (law:∀ k:ℕ, q (k+2)=q (k+1)+q k ∨ 2*q (k+1)+q k ≤ q (k+2))
    (copy:∀ k a L:ℕ, (∀ i:ℕ, a ≤ i → i ≤ a+L → ¬hit k i) → 
      block s a L=block s (a+q k) L)
    (same:∀ k i j:ℕ, i < j → hit k i → hit k j → i+q (k+1) ≤ j)
    (adjacent:∀ k i j:ℕ, hit (k+1) i → hit (k+2) j → 
      i+q (k+1) ≤ j ∨ j+q (k+1) ≤ i):repeatWithin s C (400*(C+3)) := by
  classical
  by_contra no
  let e:=C+3
  have qpos (k:ℕ):0 < q k:=by
    induction k with
    | zero=>omega
    | succ k ih=>exact ih.trans (growth k)
  have window (k:ℕ) (small:q k ≤ 70*e):
      ∃ t:ℕ, hit k t ∧ t ≤ q k+e ∧ q (k+1) ≤ t+q k+e:=by
    obtain ⟨t, v, l, r⟩:=hit_bounds (qpos k) (by dsimp[e] at small;omega) no (hit k)
      (copy k) (same k)
    exact ⟨t, v, by dsimp[e];omega, by dsimp[e];omega⟩
  have cap (k:ℕ) (small:q k ≤ 70*e):q (k+1) ≤ 2*q k+2*e:=by
    obtain ⟨_, _, l, r⟩:=window k small
    omega
  have grows (k:ℕ):k < q k:=by
    induction k with
    | zero=>omega
    | succ k ih=>have h:=growth k;omega
  have ex:∃ k:ℕ, 2*e < q k:=⟨2*e, grows _⟩
  let k:=Nat.find ex
  have high:2*e < q k:=Nat.find_spec ex
  have kn:k≠0:=by intro v;rw [v, initial] at high;dsimp[e] at high;omega
  obtain ⟨p, pe⟩:=Nat.exists_eq_succ_of_ne_zero kn
  have prev:q p ≤ 2*e:=by
    have h:=Nat.find_min ex (m:=p) (by change p < k;omega)
    omega
  have Q:q k ≤ 6*e:=by have h:=cap p (by omega);rw [pe];exact h.trans (by omega)
  have Q1:q (k+1) ≤ 14*e:=by have h:=cap k (by omega);omega
  have Q2:q (k+2) ≤ 30*e:=by exact (cap (k+1) (by omega)).trans (by omega)
  have Q3:q (k+3) ≤ 62*e:=by exact (cap (k+2) (by omega)).trans (by omega)
  obtain ⟨i, vi, iu, il⟩:=window (k+1) (by omega)
  obtain ⟨j, vj, ju, jl⟩:=window (k+2) (by omega)
  obtain ⟨l, vl, lu, ll⟩:=window (k+3) (by omega)
  have h1:=growth k
  have h2:=growth (k+1)
  have L0:=law k
  have L1:=law (k+1)
  have L2:=law (k+2)
  have O1:=adjacent k i j vi vj
  have O2:=adjacent (k+1) j l vj vl
  have cap2:=cap (k+2) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at il jl ll h2 L1 L2 O2 cap2
  clear pe prev kn Q Q1 Q2 Q3
  omega

#print axioms schedule_repeat
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

